import argparse
import hashlib
import re
import subprocess
from struct import unpack_from
from pathlib import Path

from loader import check_mapping, executable_mappings, read_text

llvm = Path('/opt/llvm/bin')
def command(tool, *args):
    return subprocess.check_output([llvm / tool, *args], text=True)

def decode(source, bytewidth):
    return b''.join(int(x, 16).to_bytes(bytewidth, 'little')
                    for x in re.findall(r'0x([a-f0-9]+)', source))

def model(path, isa):
    source = (path / isa / 'Image.lean').read_text()
    if isa == 'ARM64':
        return decode(source.split('def imageWords')[1].split(']')[0], 4), 0x240, ()
    if isa == 'X86_64':
        return decode(source.split('def image :')[1].split(']')[0], 1), 0x277, ()
    blob = bytearray()
    gaps = []
    for function in ('decode', 'measure', 'encodeSize', 'encode'):
        offset = int(re.search(r'def ' + function + r'Offset : Nat := (\S+)', source)[1], 0)
        data = re.search(r'def ' + function + r'Instructions[^\n]+\n(.*?)\n\]', source, re.S)[1]
        if len(blob) < offset:
            gaps.append((len(blob), offset))
        blob.extend(bytes(offset-len(blob)))
        blob.extend(decode(data, 1))
    return bytes(blob), 0x1ce, tuple(gaps)

def check_call(isa, address, target, data):
    word = int.from_bytes(data[:4], 'little')
    if isa == 'ARM64':
        assert word >> 26 == 0b100101
        displacement, width, advance = (word & 0x3ffffff) << 2, 28, 0
    elif isa == 'RISCV64':
        assert word & 0xfff == 0xef
        displacement = (((word >> 31) << 20) | (((word >> 12) & 255) << 12)
                        | (((word >> 20) & 1) << 11) | (((word >> 21) & 1023) << 1))
        width, advance = 21, 0
    else:
        assert data[0] == 0xe8
        displacement, width, advance = int.from_bytes(data[1:5], 'little'), 32, 5
    if displacement >= 1 << (width - 1):
        displacement -= 1 << width
    return address + advance + displacement == target

def relocations(path, blob, os):
    if os == 'linux':
        listing = command('llvm-readobj', '--relocations', '--dyn-relocations', '--dynamic-table', path)
        assert 'TEXTREL' not in listing
        return [int(x, 16) for x in re.findall(r'^\s*0x([a-f0-9]+) R_', listing, re.I | re.M)]
    if os == 'windows':
        pe = unpack_from('<I', blob, 60)[0]
        base = unpack_from('<Q', blob, pe + 24 + 24)[0]
        listing = command('llvm-readobj', '--coff-basereloc', path)
        return [base + int(x, 16) for x in re.findall(r'Address: 0x([a-f0-9]+)', listing, re.I)]
    headers = command('llvm-objdump', '--macho', '--private-headers', path)
    assert 'LC_DYLD_CHAINED_FIXUPS' not in headers
    listing = command('llvm-objdump', '--macho', '--rebase', '--bind', '--weak-bind', '--lazy-bind', path)
    return [int(x, 16) for x in re.findall(r'^\s*__\S+\s+__\S+\s+0x([a-f0-9]+)', listing, re.I | re.M)]


parser = argparse.ArgumentParser()
parser.add_argument('artifacts', type=Path)
parser.add_argument('models', type=Path)
args = parser.parse_args()

for os in ('linux', 'macos', 'windows'):
    for isa in ('ARM64', 'X86_64', 'RISCV64'):
        if isa == 'RISCV64' and os != 'linux':
            continue
        expected, extent, gaps = model(args.models, isa)
        for name in ('node', 'runner'):
            path = args.artifacts / f'{os}-{isa.lower()}' / (name + ('.exe' if os == 'windows' else ''))
            blob = path.read_bytes()
            start, text = read_text(llvm, path, '__text' if os == 'macos' else '.text')
            nm = command('llvm-nm', '-an', path)
            names = {}
            for addr, name in re.findall(r'^([0-9a-f]+) [tT] _?(rlp_decode|discv5_enr_decode|discv5_handle_message)$', nm, re.M):
                assert name not in names
                names[name] = int(addr, 16)
            target = names['rlp_decode']
            offset = target - start
            actual = text[offset:offset + len(expected)]
            assert len(actual) == len(expected)
            for index, (seen, modeled) in enumerate(zip(actual, expected)):
                assert seen == modeled or any(a <= index < b for a, b in gaps), (path, index)
            for left, right in gaps:
                assert actual[left:right] == bytes.fromhex('0100'), (path, left, right)
            mappings = tuple(executable_mappings(blob, os, isa))
            pad = 2 if isa == 'RISCV64' else 0
            check_mapping(blob, mappings, target, actual)
            protected = [(target, target + len(actual))]
            calls = []
            for caller in ('discv5_enr_decode', 'discv5_handle_message'):
                first = names[caller]
                all_symbols = map(lambda it: int(it, 16), re.findall(r"^([0-9a-f]+) [tT] ", nm, re.M))
                last = min(symbol for symbol in all_symbols if symbol > first)
                asm = command("llvm-objdump", "-d", f"--start-address={first}", f"--stop-address={last}", path)
                call, = [int(x, 16) for x in re.findall(r'^\s*([0-9a-f]+):[^\n]+ <_?rlp_decode>$', asm, re.M)]
                width = 5 if isa == 'X86_64' else 4
                instruction = text[call-start:call-start+width]
                check_mapping(blob, mappings, call, instruction)
                assert check_call(isa, call, target, instruction)
                calls.append(f'{caller}={call:#x}')
                protected.append((call, call + width))
            fixups = relocations(path, blob, os)
            for site in fixups:
                assert all(site + 8 <= lo or hi <= site for lo, hi in protected), (path, hex(site))
            print(path, hashlib.sha256(blob).hexdigest(), f'decoder={target:#x}',
                  f'length={extent:#x}', f'image={len(actual):#x}', f'fixups={len(fixups)}',
                  f'padding={actual[extent:extent+pad].hex()}', *calls, flush=True)
