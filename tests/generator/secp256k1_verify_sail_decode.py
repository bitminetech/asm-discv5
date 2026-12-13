"""Generate genuine Sail decoder certificates for every linked wrapper chunk."""
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[2]
directory = ROOT / "lean/ImportedProofs/Secp256k1Verify/RISCV64/UserDecode"
module_root = "ImportedProofs.Secp256k1Verify.RISCV64"
namespace = "Discv5.Imported.Secp256k1Verify.RISCV64"
source = (directory.parent / "Code.lean").read_text()
section = source.split("def instructions", 1)[1].split("]", 1)[0]
words = [(int(width), int(word, 16)) for width, word in re.findall(r"little ([24]) 0x([\da-f]+)\b", section)]
if not words:
    raise ValueError("No linked instructions")
batch_size = 24


def generate_chunk(start, stop, module):
    preamble = f"""import {module_root}.Code
import Models.RISCV64SailDecodeChunks
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace {namespace}

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.X25519.Invert.RISCV64 (callerInstruction)

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000

private abbrev Certificate := ChunkImageDecodeAt callerInstruction decodeChunk instructions

"""
    fragments = [preamble]
    for index in range(start, stop):
        size, word = words[index]
        raw = "#[" + ", ".join(map(str, word.to_bytes(size, "little"))) + "]"
        width = size * 8
        fragments.append(f"""private theorem decode{index} (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m {index} := by
  have native : instructions[{index}]! = {raw} := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode{width} (0x{word:x}#{width}) in m under profile as callerInstruction
    agrees (decodeChunk {raw})

""")
    indexes = ", ".join(map(str, range(start, stop)))
    cases = " | ".join(["rfl"] * (stop - start) + ["⟨⟩"])
    fragments.append(f"""def {module}Indexes : List Nat := [{indexes}]

theorem {module}Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ {module}Indexes) : Certificate m i := by
  simp only [{module}Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with {cases}
""")
    fragments.extend(f"  · exact decode{i} m profile\n" for i in range(start, stop))
    fragments.append(f"  · exact False.elim ‹False›\n\nend {namespace}\n")
    (directory / f"{module}.lean").write_text("".join(fragments))


def generate_dispatch(modules):
    imports = "".join(f"import {module_root}.UserDecode.{name}\n" for _, _, name in modules)
    begin = f"""
namespace {namespace}

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.X25519.Invert.RISCV64 (callerInstruction)

set_option maxRecDepth 100000
set_option maxHeartbeats 25000000

theorem wrapper_user_decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (bound : i < instructions.length) :
    ChunkImageDecodeAt callerInstruction decodeChunk instructions m i := by
  have total : instructions.length = {len(words)} := by decide +kernel
  rw [total] at bound
"""
    cases = []
    for start, stop, name in modules:
        constraint = "  exact"
        if stop < len(words):
            cases.append(f"  by_cases h{start} : i < {stop}\n")
            constraint = "  · exact"
        cases.append(f"""{constraint} {name}Decode m profile i (by
      simp only [{name}Indexes, List.mem_cons, List.not_mem_nil]
      omega)
""")
    (directory.parent / "UserDecode.lean").write_text(imports + begin + "".join(cases) +
                                                     f"\nend {namespace}\n")


if __name__ == "__main__":
    modules = [(start, min(start + batch_size, len(words)), f"Wrapper{start // batch_size:02}")
               for start in range(0, len(words), batch_size)]
    for start, stop, module in modules:
        generate_chunk(start, stop, module)
    generate_dispatch(modules)
