"""Extract the Step stack profile from the linked LLVM disassembly.

Each function has a fixed stack depth at each reachable PC. Both edges of
conditional branches are explored. The x86 depth includes the incoming return
address. Recursive calls, indirect transfers and inconsistent joins fail.
"""

from functools import lru_cache
import re
import subprocess


def number(value):
    return int(value.lstrip("#$"), 0)


def instructions(binary, isa):
    output = subprocess.check_output(["llvm-objdump", "-d", binary], text=True)
    result = {}
    for line in output.splitlines():
        head, _, text = line.strip().partition("\t")
        address, colon, raw = head.partition(":")
        if not colon or not text or not re.fullmatch("[0-9a-f]+", address):
            continue
        pc = int(address, 16)
        width = len(bytes.fromhex(raw))
        words = text.split(None, 1)
        args = words[1] if len(words) == 2 else ""
        if isa == "x86_64":
            args = args.split("#")[0].strip()
        if pc in result:
            raise ValueError(f"{binary}: overlapping code at {pc:#x}")
        result[pc] = width, words[0], args
    return result


def stack_delta(isa, op, args, t0):
    if isa == "x86_64":
        if op in ("pushq", "popq") and args != "%rsp":
            return 8 if op == "pushq" else -8
        if re.search(r"(?:^|, )%(?:esp|sp|spl)$", args) or op in ("enter", "enterq", "pushw", "popw"):
            raise ValueError(f"unexpected stack adjustment {op} {args}")
        if args == "%rsp" or args.endswith(", %rsp"):
            if op in ("subq", "addq") and args.startswith("$"):
                return (1 if op == "subq" else -1) * number(args.split(",")[0])
            raise ValueError(f"unrecognized rsp use {op} {args}")
        return 0
    if isa == "arm64":
        if args.startswith("wsp, "):
            raise ValueError(f"unrecognized wsp use {op} {args}")
        if "[sp," in args and args.endswith("]!"):
            return -number(args.split("[sp, ")[1][:-2])
        if "[sp], " in args:
            return -number(args.split("[sp], ")[1])
    if args.startswith("sp, "):
        if isa == "riscv64" and op == "add" and args == "sp, sp, t0" and t0 is not None:
            return -t0
        if op in ("addi", "add", "sub") and args.startswith("sp, sp, ") and args.count(",") == 2:
            return (1 if op == "sub" else -1) * number(args.split(", ")[2])
        raise ValueError(f"unrecognized sp use {op} {args}")
    return 0


def stack_profile(binary, isa, entry, calls):
    rows = instructions(binary, isa)
    incoming = 8 if isa == "x86_64" else 0
    direct = {}
    active = set()

    @lru_cache(None)
    def peak(start):
        if start in active:
            raise ValueError(f"{binary}: recursive call at {start:#x}")
        active.add(start)
        pending = [(start, incoming, None)]
        seen = {}
        maximum = incoming
        returned = False
        while pending:
            pc, depth, t0 = pending.pop()
            if pc not in rows:
                raise ValueError(f"{binary}: no instruction at {pc:#x}")
            width, op, args = rows[pc]
            # The RV64 long frame adjustment is a straight-line lui/addi/add.
            if (pc, t0) in seen:
                if seen[pc, t0] != depth:
                    raise ValueError(f"{binary}: conflicting depths at {pc:#x}")
                continue
            seen[pc, t0] = depth
            if op in ("ret", "retq"):
                if depth != incoming or args:
                    raise ValueError(f"{binary}: invalid return at {pc:#x}")
                returned = True
                continue
            call = op in ("bl", "callq", "jal")
            jump = op in ("b", "jmp", "j")
            branch = (op.startswith(("b.", "cbz", "cbnz", "tbz", "tbnz")) if isa == "arm64" else
                      op.startswith("j") if isa == "x86_64" else
                      op.startswith(("beq", "bne", "bge", "blt", "bgt", "ble")))
            if call or jump or branch:
                dest = re.search(r"(?:^|,\s+)(0x[\da-f]+)(?: |$)", args)
                if not dest:
                    raise ValueError(f"{binary}: unresolved {op} at {pc:#x}")
                target = int(dest[1], 16)
                if call:
                    child = peak(target)
                    maximum = max(maximum, depth + child)
                    if start == entry:
                        direct[pc - start] = (target, depth, child)
                else:
                    pending.append((target, depth, None))
                if jump:
                    continue
            elif op in ("jalr", "jr", "br", "blr", "leave", "leaveq", "ud2", "call", "jmpq", "loop") or op.startswith((".", "<")):
                raise ValueError(f"{binary}: unsupported {op} at {pc:#x}")
            depth += stack_delta(isa, op, args, t0)
            if depth < incoming:
                raise ValueError(f"{binary}: stack underflow at {pc:#x}")
            maximum = max(maximum, depth)
            if isa == "riscv64" and op == "lui" and args.startswith("t0, "):
                t0 = ((number(args[4:]) + 2**19) % 2**20 - 2**19) * 4096
            elif op == "addi" and args.startswith("t0, t0, ") and t0 is not None:
                t0 += number(args[8:])
            else:
                t0 = None
            pending.append((pc + width, depth, t0))
        if not returned:
            raise ValueError(f"{binary}: no return at {start:#x}")
        active.remove(start)
        return maximum

    size = peak(entry)
    if {site: data[0] for site, data in direct.items()} != calls:
        raise ValueError(f"{binary}: stack walk disagrees with the linked Step edges")
    return {"peak": size, "frames": [list(direct[site][1:]) for site in sorted(direct)]}
