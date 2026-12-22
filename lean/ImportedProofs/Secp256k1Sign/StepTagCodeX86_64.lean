import ImportedProofs.Secp256k1Sign.StepAdvanceX86_64
import ImportedProofs.Secp256k1Sign.StepTag

namespace Discv5.Step.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 44000
set_option maxHeartbeats 6000000

def tagOffset : Option Tag → Nat
  | some .datagram => 144
  | some .addNode => 219
  | some .lookup => 257
  | some .endpoint => 278
  | some .entry => 333
  | some .opened => 430
  | none => 448

def tagDelta (t : Tag) : Word := BitVec.ofNat 64 (tagOffset t.next - (tagOffset (some t) + 6))

def bodyOffset : Option Tag → Nat
  | some t => tagOffset (some t) + 6
  | none => 448

def tagCode (t : Tag) : List Instr :=
  [⟨.bin .cmp .q (.reg .rcx) (.imm t.value),4⟩,⟨.jcc .ne (tagDelta t),2⟩]

set_option maxHeartbeats 36000000 in
theorem tag_decoded (l : LinkLayout) (t : Tag) :
    let n := tagOffset (some t)
    [decodeAt l n,decodeAt l (n+4)] = (tagCode t).map some := by
  cases l <;> cases t <;> decide +kernel

end Discv5.Step.X86_64
