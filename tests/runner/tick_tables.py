"""
Write the tick table of every documented function into the Results section
of its document (ARCHITECTURE.md section 10).

Usage: python3 -I tests/runner/tick_tables.py RESULTS_DIR BUILD_DIR [--receipt PATH]
Runs from the repo root.

- RESULTS_DIR holds results-<os>-<isa>.txt: the runner output of each target.
  Its "FUNCTION <name> PASS" lines give the functions whose vectors all passed.
- BUILD_DIR holds the per-target libasm-discv5.a archives.

Each OS tick requires its target archive and a direct pass for this function.
Caller coverage cannot establish which branches or helpers actually ran.
An equal cell requires a baseline proof receipt
from the same CI attempt covering every supported OS for that ISA.
"""

import argparse
import glob
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import sys

OSES = ("linux", "windows", "macos")
ISAS = (("x86_64", "x86-64"), ("arm64", "ARM64"), ("riscv64", "RISC-V"))
SUPPORTED = {(o, i) for o in OSES for i, _ in ISAS} - {("windows", "riscv64"), ("macos", "riscv64")}
TICK = "✅"
MARKER = "<!-- CI generates the tick table for each function here. -->"


def documented():
    """[(path, [(function, role)])] in document order."""
    docs = []
    for path in sorted(glob.glob("docs/reference/*.md")):
        functions, current = [], None
        with open(path, encoding="utf-8") as f:
            for line in f:
                m = re.match(r"## Function `([^`]+)`", line)
                if m:
                    current = [m.group(1), None]
                    functions.append(current)
                elif line.startswith("## "):
                    current = None
                elif current:
                    m = re.match(r"- Role: (L[012])\.", line)
                    if m:
                        current[1] = m.group(1)
        if functions:
            docs.append((path, [tuple(f) for f in functions]))
    return docs


def passed(results_dir, build_dir, os_name, isa):
    """Only unambiguous function results for a built target can earn OS ticks."""
    if (os_name, isa) not in SUPPORTED:
        return set()
    archive = Path(build_dir) / f"{os_name}-{isa}" / "libasm-discv5.a"
    log = Path(results_dir) / f"results-{os_name}-{isa}.txt"
    if not archive.is_file() or not archive.stat().st_size or not log.is_file():
        return set()
    verdicts = {}
    for line in log.read_text(encoding="utf-8", errors="replace").splitlines():
        fields = line.split()
        if len(fields) >= 2 and fields[0] == "FUNCTION":
            name = fields[1]
            verdicts[name] = verdicts.get(name, True) and fields[2:] == ["PASS"]
    return {name for name, ok in verdicts.items() if ok}


def validate_windows_winsock_evidence(claim, record, kinds, imports, environment, key):
    isa = claim["isa"]
    arm = isa == "arm64"
    archive = record["archive"]
    archive_base = int(archive["address"], 16)
    expected_relocations = []
    for binding in imports:
        instruction = archive_base + binding["offset"]
        relocation = {**{k: binding[k] for k in ("symbol", "type")}, "instruction": hex(instruction)}
        if not arm:
            relocation["relocation"] = hex(instruction + 1)
        expected_relocations.append(relocation)
    if archive.get("peImportRelocations") != expected_relocations:
        raise ValueError(f"missing {isa} Winsock relocations for {claim['function']}")
    for kind in kinds - {"archive"}:
        linked = record[kind]
        base = int(linked["address"], 16)
        evidence = linked.get(key, [])
        if len(evidence) != len(imports):
            raise ValueError(f"missing {isa} Winsock import bindings for {claim['function']}")
        for operation, entry in zip(environment["operations"], evidence, strict=True):
            site = base + operation["offset"]
            stub = site + operation["stubDelta"]
            if arm:
                slot = (stub & ~0xFFF) + operation["iatPageDelta"] + operation["iatOffset"]
                imm = operation["stubDelta"] // 4
                call = (0x94000000 | imm).to_bytes(4, "little")
                pages = operation["iatPageDelta"] // 4096
                page = 0x90000010 | ((pages & 3) << 29) | ((pages >> 2) << 5)
                load = 0xF9400210 | ((operation["iatOffset"] // 8) << 10)
                thunk = b"".join(word.to_bytes(4, "little") for word in (page, load, 0xD61F0200))
            else:
                slot = stub + operation["iatDelta"]
                call = b"\xe8" + (operation["stubDelta"] - 5).to_bytes(4, "little", signed=True)
                thunk = b"\xff\x25" + (operation["iatDelta"] - 6).to_bytes(4, "little", signed=True)
            expected = {
                "instruction": hex(site), "stub": hex(stub), "slot": hex(slot),
                "symbol": operation["operation"], "library": environment["library"],
                "apiAbi": environment["apiAbi"], "artifactSha256": linked["sha256"],
                "callEncoding": call.hex(), "stubEncoding": thunk.hex(),
                "stubSha256": hashlib.sha256(thunk).hexdigest(),
            }
            if entry != expected:
                raise ValueError(f"incorrect {isa} {operation['operation']} binding")


def unique_fields(pairs):
    obj = {}
    for key, value in pairs:
        if key in obj:
            raise ValueError(f"duplicate receipt field {key}")
        obj[key] = value
    return obj


def validate_manifest(receipt, registry, root):
    """Validate the final merger output again at the point of publication."""
    workflow = (root / registry["WORKFLOW"]).read_bytes()
    if (receipt["toolchain"] != registry["TOOLCHAIN"] or
            receipt["permittedAxioms"] != registry["AXIOMS"] or
            receipt["workflowSHA256"] != hashlib.sha256(workflow).hexdigest() or
            not re.fullmatch(r"sha256:[0-9a-f]{64}", receipt["verifierImage"])):
        raise ValueError("unexpected equality verifier metadata")
    registered = registry["read_claims"](root)
    if not registered or len(receipt["checked"]) != len(registered):
        raise ValueError("incomplete equality registry")
    for approved, row in zip(registered, receipt["checked"]):
        expected = {**approved, "proof": "equal", "theorem": registry["theorem_name"](approved)}
        if {k: v for k, v in row.items() if k != "artifacts"} != expected:
            raise ValueError("equality receipt differs from the registered claims")


def checked_proofs(receipt_path, roles):
    if receipt_path is None:
        return set()
    receipt = json.loads(receipt_path.read_text(), object_pairs_hook=unique_fields)
    for field, key in (("candidate", "DISCV5_CANDIDATE_COMMIT"), ("expectedCommit", "DISCV5_EXPECTED_COMMIT"),
                       ("ciRun", "GITHUB_RUN_ID"), ("ciAttempt", "GITHUB_RUN_ATTEMPT")):
        if not os.environ.get(key) or receipt[field] != os.environ[key]:
            raise ValueError(f"equal receipt does not match {key}")
    checked = {}
    call_targets = set()
    registry = runpy.run_path(str(Path(__file__).with_name("check_equal.py")))
    imports = runpy.run_path(str(Path(__file__).with_name("check_imported_equal.py")))
    validate_manifest(receipt, registry, Path(__file__).resolve().parents[2])
    for claim in receipt["checked"]:
        function, isa = claim["function"], claim["isa"]
        key = (function, isa)
        supported = {f"{os_name}-{isa}" for os_name, machine in SUPPORTED if machine == isa}
        shell = "os" in claim
        environment = registry["environment_boundary"](claim)
        imported_call = imports["imported_call"](claim)
        if shell:
            registry["shell_calls"](claim)
        targets = {f"{claim['os']}-{isa}"} if shell else supported
        artifacts = claim["artifacts"]
        previous = checked.setdefault(key, set())
        if (function not in roles or not targets or not targets <= supported or previous & targets or
            claim["proof"] != "equal" or set(artifacts) != targets or
            (shell and claim["profile"] not in registry["SHELL_PROFILES"])):
            raise ValueError(f"incomplete or duplicate equal receipt for {isa}.{function}")
        for target, record in artifacts.items():
            if not record["profile"] or not record["loadMapping"] or record["symbol"] != function:
                raise ValueError(f"missing profile or loader binding for {target}.{function}")
            expected_symbol = claim.get("macosSymbol", function) if target.startswith("macos-") else function
            if record.get("nativeSymbol", function) != expected_symbol:
                raise ValueError(f"incorrect native symbol binding for {target}.{function}")
            kinds = {"archive", "runner", "node"}
            if "runnerAbsent" in record:
                if not shell or "runner" in record or not re.fullmatch(r"[0-9a-f]{64}", record["runnerAbsent"]):
                    raise ValueError(f"invalid runner absence for {target}.{function}")
                kinds.remove("runner")
            for artifact in kinds:
                evidence = record[artifact]
                if (not re.fullmatch(r"[0-9a-f]{64}", evidence["sha256"]) or evidence["length"] <= 0
                    or not re.fullmatch(r"0x[0-9a-f]+", evidence["address"])):
                    raise ValueError(f"missing {artifact} identity for {target}.{function}")
            if environment is not None:
                if record.get("environment") != registry["environment_evidence"](record, environment):
                    raise ValueError(f"incorrect environment binding for {target}.{function}")
            elif "environment" in record:
                raise ValueError(f"unregistered environment binding for {target}.{function}")
            windows_close = registry["system_windows_close_imports"](claim)
            if windows_close:
                validate_windows_winsock_evidence(claim, record, kinds, windows_close, environment,
                                                  "winsockCloseImports")
            windows_receive = registry["system_windows_receive_imports"](claim)
            if windows_receive:
                validate_windows_winsock_evidence(claim, record, kinds, windows_receive, environment,
                                                  "winsockReceiveImports")
            if isa == "x86_64":
                windows_send = registry["system_windows_send_imports"](claim)
                if windows_send:
                    validate_windows_winsock_evidence(claim, record, kinds, windows_send, environment,
                                                      "winsockSendImports")
            imports["check_receipt"](target, record, imported_call)
            rng_import = registry["system_rng_import"](claim)
            if rng_import is not None:
                validate_rng_evidence(claim, record, kinds, rng_import)
            expected_calls = {(call["offset"], call["function"]) for call in claim.get("localCalls", [])}
            calls = record.get("linkedCalls", [])
            if {(call["offset"], call["symbol"]) for call in calls} != expected_calls or len(calls) != len(expected_calls):
                raise ValueError(f"incomplete call bindings for {target}.{function}")
            for call in calls:
                if set(call["locations"]) != kinds:
                    raise ValueError(f"incomplete linked locations for {target}.{function}")
                call_targets.add((call["symbol"], isa, target))
        previous.update(targets)
    if any(target not in checked.get((fn, isa), ()) for fn, isa, target in call_targets):
        raise ValueError("equal receipt is missing verified callee claims")
    return covered_isas(checked)


def covered_isas(checked):
    """A partial set of OS-specific shell claims does not complete an ISA."""
    return {(function, isa) for (function, isa), targets in checked.items()
            if targets and targets == {f"{os_name}-{isa}" for os_name, machine in SUPPORTED if machine == isa}}


def validate_rng_evidence(claim, record, kinds, binding):
    """Validate named RNG evidence and its call/thunk/IAT address relationships."""
    env, isa = claim["environment"], claim["isa"]
    offset = binding["offset"]
    address = int(record["archive"]["address"], 16)
    instruction = address + offset
    relocation = record["archive"].get("rngImportRelocation")
    if claim["profile"] == "linked-shell-macos-arm64-rng":
        evidence = record["archive"].get("rngImportRelocations", {})
        try:
            stub = int(evidence["stub"], 16)
            call = bytes.fromhex(evidence["callEncoding"])
        except (KeyError, TypeError, ValueError) as error:
            raise ValueError("missing macOS named RNG archive evidence") from error
        pair = [{"address": hex(stub), "type": "ARM64_RELOC_GOT_LOAD_PAGE21", "symbol": binding["symbol"]},
                {"address": hex(stub + 4), "type": "ARM64_RELOC_GOT_LOAD_PAGEOFF12", "symbol": binding["symbol"]}]
        word = int.from_bytes(call, "little")
        immediate = ((word & 0x03ffffff) ^ (1 << 25)) - (1 << 25)
        target = instruction + 4 * immediate
        if (len(call) != 4 or word >> 26 != 0b100101 or target != stub or
            evidence.get("instruction") != hex(instruction) or evidence.get("artifactSha256") != record["archive"]["sha256"] or
            evidence.get("symbol") != binding["symbol"] or evidence.get("relocations") != pair):
            raise ValueError("incorrect macOS named RNG archive binding")
    elif claim["profile"] == "linked-shell-macos-x86_64-rng":
        evidence = record["archive"].get("rngImportRelocations", {})
        try:
            stub = int(evidence["stub"], 16)
            call = bytes.fromhex(evidence["callEncoding"])
        except (KeyError, TypeError, ValueError) as error:
            raise ValueError("missing macOS named RNG archive evidence") from error
        relocation = [{"address": hex(stub + 2), "type": "X86_64_RELOC_GOT", "symbol": binding["symbol"]}]
        branches = [r for r in record["archive"].get("localRelocations", []) if r.get("offset") == offset + 1]
        branch = {"offset": offset + 1, "type": "X86_64_RELOC_BRANCH", "targetSymbol": ".Lshell_clock_entropy"}
        if (branches != [branch] or len(call) != 5 or call[0] != 0xe8 or
            instruction + 5 + int.from_bytes(call[1:], "little", signed=True) != stub or
            evidence.get("instruction") != hex(instruction) or evidence.get("artifactSha256") != record["archive"]["sha256"] or
            evidence.get("symbol") != binding["symbol"] or evidence.get("relocations") != relocation):
            raise ValueError("incorrect macOS named RNG archive binding")
    else:
        expected = {"instruction": hex(instruction), "relocation": hex(instruction + (isa == "x86_64")),
                    "type": binding["type"], "symbol": binding["symbol"]}
        if relocation != expected:
            raise ValueError("incorrect named RNG archive relocation")
    for kind in kinds - {"archive"}:
        artifact = record[kind]
        evidence = artifact.get("rngImport", {})
        pc = int(artifact["address"], 16) + offset
        try:
            stub = int(evidence["stub"], 16)
            slot = int(evidence["slot"], 16)
            call = bytes.fromhex(evidence["callEncoding"])
            code = bytes.fromhex(evidence["stubEncoding"])
        except (KeyError, TypeError, ValueError) as error:
            raise ValueError("missing named RNG call, thunk or slot") from error
        if (evidence.get("instruction") != hex(pc) or evidence.get("artifactSha256") != artifact["sha256"] or
            evidence.get("library") != env["library"] or evidence.get("symbol") != binding["symbol"] or
            evidence.get("apiAbi") != env["apiAbi"] or hashlib.sha256(code).hexdigest() != evidence.get("stubSha256")):
            raise ValueError("named RNG evidence does not match its artifact or import")
        if isa == "x86_64":
            if len(call) != 5 or call[0] != 0xe8 or len(code) != 6 or code[:2] != b"\xff\x25":
                raise ValueError("invalid named RNG x86 call or thunk")
            target = pc + 5 + int.from_bytes(call[1:], "little", signed=True)
            expected_slot = stub + 6 + int.from_bytes(code[2:], "little", signed=True)
        else:
            if len(call) != 4 or len(code) != 12:
                raise ValueError("invalid named RNG ARM64 call or thunk")
            word = int.from_bytes(call, "little")
            page, load, branch = (int.from_bytes(code[i:i+4], "little") for i in (0, 4, 8))
            if (word >> 26 != 0b100101 or page & 0x9f00001f != 0x90000010 or
                load & 0xffc003ff != 0xf9400210 or branch != 0xd61f0200):
                raise ValueError("invalid named RNG ARM64 call or thunk")
            imm = word & 0x03ffffff
            target = pc + 4 * ((imm ^ (1 << 25)) - (1 << 25))
            pages = (((page >> 5) & 0x7ffff) << 2) | ((page >> 29) & 3)
            pages = (pages ^ (1 << 20)) - (1 << 20)
            expected_slot = (stub & ~0xfff) + 4096 * pages + 8 * ((load >> 10) & 0xfff)
        if target != stub or expected_slot != slot:
            raise ValueError("named RNG call, thunk and slot are inconsistent")


def table(function, results, proofs):
    lines = [f"### `{function}`", "", "| ISA | Linux | Windows | macOS | `equal` |", "|---|---|---|---|---|"]
    for isa, label in ISAS:
        cells = [TICK if function in results.get((o, isa), ()) else "" for o in OSES]
        proof = TICK if (function, isa) in proofs else ""
        lines.append("| " + " | ".join([label] + cells + [proof]) + " |")
    return "\n".join(lines)


def main(results_dir, build_dir, receipt_path):
    docs = documented()
    roles = {f: r for _, functions in docs for f, r in functions}
    proofs = checked_proofs(receipt_path, roles)
    results = {(os_name, isa): passed(results_dir, build_dir, os_name, isa) for os_name, isa in SUPPORTED}
    for path, functions in docs:
        with open(path, encoding="utf-8") as f:
            text = f.read()
        m = re.search(r"^## Results\n", text, re.M)
        if not m:
            sys.exit(f"{path}: no Results section")
        end = re.search(r"^## ", text[m.end():], re.M)
        rest = text[m.end() + end.start():] if end else ""
        tables = "\n\n".join(table(f, results, proofs) for f, _ in functions)
        new = text[: m.end()] + "\n" + MARKER + "\n\n" + tables + "\n" + ("\n" + rest if rest else "")
        if new != text:
            with open(path, "w", encoding="utf-8") as f:
                f.write(new)
            print(f"updated {path}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("results")
    parser.add_argument("build")
    parser.add_argument("--receipt", type=Path)
    args = parser.parse_args()
    main(args.results, args.build, args.receipt)
