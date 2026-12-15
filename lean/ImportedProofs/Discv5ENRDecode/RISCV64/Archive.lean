import ImportedProofs.Discv5ENRDecode.RISCV64.Linked

namespace Discv5.ENRDecode.RISCV64

open Discv5.LogDistance.RISCV64 (Site Encoding)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


/-- Before relaxation the assembler emits an AUIPC/JALR pair for every call.
The local branch and literal immediates are resolved by the ELF linker. -/
def archiveInstruction (site : Nat) (ins : Encoding) : List (BitVec 8) :=
  if site ∈ externalCallSites then [0x97, 0, 0, 0, 0xe7, 0x80, 0, 0]
  else match ins with
  | .base word =>
    if word &&& 0x7f = 0x63 then Encoding.bytes (.base (word &&& 0x01fff07f))
    else if site = 434 then Encoding.bytes (.base (word &&& 0x000fffff))
    else Encoding.bytes (.base word)
  | .compressed half =>
    if half &&& 0xe003 = 0xa001 then Encoding.bytes (.compressed (half &&& 0xe003))
    -- The backward C.BNEZ at +402 is already resolved in the object.
    else if site = 858 ∨ site = 990 then Encoding.bytes (.compressed (half &&& 0xe383))
    else Encoding.bytes (.compressed half)

def archiveFrom (linked : LinkedImage) : List UInt8 :=
  ((starts.zip (encodings linked)).flatMap (fun p => archiveInstruction p.1 p.2)).map UInt8.ofBitVec

def archiveBytes := archiveFrom .node

theorem archive_same (linked : LinkedImage) : archiveFrom linked = archiveBytes := by
  cases linked <;> decide +kernel

theorem archive_extent : archiveBytes.length = 1096 := by decide +kernel

end Discv5.ENRDecode.RISCV64
