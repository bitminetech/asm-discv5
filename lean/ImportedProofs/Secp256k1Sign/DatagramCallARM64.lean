import ImportedProofs.Secp256k1Sign.DatagramCodeARM64

namespace Discv5.OnDatagram.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (decodeAt)

def branch (l : LinkLayout) (e : Edge) : Instr :=
  .bl (BitVec.ofInt 64 (targetOffset l e - site e))

theorem call_decoded (l : LinkLayout) (e : Edge) :
    decodeAt (image l) (site e) = some (branch l e) := by
  have h : e ∈ edges := by cases e <;> simp [edges]
  exact beq_iff_eq.mp (List.all_eq_true.mp (linked l) e h)

theorem call_effect (l : LinkLayout) (e : Edge) (base : BitVec 64) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 (site e)) :
    runDecoded [branch l e] s =
      (s.writeReg64 .lr (s.pc + 4)).setPC (base + BitVec.ofInt 64 (targetOffset l e)) := by
  simp only [branch,runDecoded,Arm64.execInstWithSvc]
  apply congrArg ((s.writeReg64 .lr (s.pc + 4)).setPC)
  rw [pc,BitVec.add_assoc]
  cases e <;> cases l <;> rfl

end Discv5.OnDatagram.ARM64
