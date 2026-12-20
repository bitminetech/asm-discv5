import pathlib
import re
import subprocess
import sys

directory = pathlib.Path(__file__).parent
supplier = pathlib.Path(sys.argv[1])
revision = "8d5954e13d12a42427acdfe4004679ca1c569168"


def pinned(path):
    return subprocess.check_output(
        ("git", "-C", str(supplier), "show", f"{revision}:lean/{path}"), text=True
    )


def words(text):
    return [(int(width), value) for width, value in re.findall(
        r"sail_decode(16|32) \((0x[\da-fA-F]+)#(?:16|32)\)", text
    )]


native_wrapper = (directory.parent / "Code.lean").read_text().split("def instructions", 1)[1].split("def exponentiateOffset", 1)[0]
wrapper = [(int(size) * 8, word) for size, word in re.findall(r"little ([24]) (0x[\da-fA-F]+)", native_wrapper)]
power = words(pinned("Proofs/P256ModPow/RISCVDecode.lean"))
multiply = sum((words(pinned(f"Proofs/RISCV64/Generated/SailP256ModMulDecode/Part{i}.lean")) for i in range(6)), [])
for name, image, native in (("Wrapper", "wrapper", wrapper), ("Power", "exponentiate", power), ("Product", "multiply", multiply)):
    if not native:
        raise ValueError(f"{image} has no instructions")
    for start in range(0, len(native), 20):
        module = f"{name}{start // 20:02}"
        stop = min(start + 20, len(native))
        preamble = f"""import ImportedProofs.Secp256k1PointAffine.RISCV64.UserStep
import ImportedProofs.Discv5ReseedRISCV64.UserDecode

namespace Discv5.Imported.Secp256k1PointAffine.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.RISCV64 (Addr)
open Crypto.X25519.Invert.RISCV64 (callerInstruction)

set_option maxRecDepth 1000000
set_option maxHeartbeats 40000000
set_option linter.unusedSimpArgs false

private abbrev chunks := (familyAt 0).bytes .{image}
private abbrev decoder := (familyAt 0).decoder .{image}
private abbrev Certificate := ChunkImageDecodeAt callerInstruction decoder chunks

"""
        proofs = []
        for index in range(start, stop):
            width, word = native[index]
            raw = "#[" + ", ".join(str(v) for v in int(word, 16).to_bytes(width // 8, "little")) + "]"
            proofs.append(f"""private theorem decode{index} (m : RegisterMachine) (profile : UserDecodeProfile m) :
    Certificate m {index} := by
  have native : chunks[{index}]! = {raw} := by decide +kernel
  unfold Certificate ChunkImageDecodeAt
  dsimp only
  rw [native]
  reseed_sail_decode{width} ({word}#{width}) in m under profile as callerInstruction
    agrees (decoder {raw})
""")
        patterns = " | ".join(["rfl"] * (stop - start) + ["⟨⟩"])
        indexes = ", ".join(map(str, range(start, stop)))
        exported = f"""
def {module}Indexes : List Nat := [{indexes}]

theorem {module}Decode (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (member : i ∈ {module}Indexes) : Certificate m i := by
  simp only [{module}Indexes, List.mem_cons, List.not_mem_nil] at member
  rcases member with {patterns}
"""
        branches = "".join(f"  · exact decode{i} m profile\n" for i in range(start, stop))
        (directory / f"{module}.lean").write_text(
            preamble + "\n".join(proofs) + exported + branches
            + "  · exact False.elim ‹False›\n\nend Discv5.Imported.Secp256k1PointAffine.RISCV64\n"
        )
    print(image, len(native))
