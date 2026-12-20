import ImportedProofs.Secp256k1Sign.RecordChangeSequence
import ImportedProofs.Secp256k1Sign.RecordChangeCodeRISCV64
import ImportedProofs.Secp256k1Sign.RecordBranchRISCV64

namespace Discv5.RecordChange.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild (stateAt)
open Discv5.RecordBuild.Change
open Discv5.RecordBuild.RISCV64 (ordinary StepOp Follows execute projectAt expectedAt)

set_option maxHeartbeats 4000000
set_option maxRecDepth 42000

def start (up : Bool) : Nat := if up then 102 else 128
def adjust (up : Bool) : List (Nat × StepOp) :=
  [(start up,ordinary ⟨.load .double 5 18 104,4⟩),
   (start up + 4,ordinary ⟨.addi 5 5 (if up then 1 else -1),2⟩),
   (start up + 6,ordinary ⟨.store .double 5 18 104,4⟩)]

theorem adjust_decoded (up : Bool) :
    ((sites.drop (if up then 38 else 47)).take 3).map projectAt = (adjust up).map expectedAt := by
  cases up <;> rfl

variable {base : Addr} {s : CPU}

private theorem basic (i : Instruction) (q : CPU) : (ordinary i).step q = i.step q := rfl

theorem adjust_ready (up : Bool) (pc : s.pc = base + BitVec.ofNat 64 (start up))
    (read : (Access.read (s.reg 18 + 104) .double).permitted s.mem = true)
    (write : (Access.write (s.reg 18 + 104) .double).permitted s.mem = true) :
    Follows base (adjust up) s := by
  let q := (ordinary ⟨.addi 5 5 (if up then 1 else -1),2⟩).step
    ((ordinary ⟨.load .double 5 18 104,4⟩).step s)
  have same : q.reg 18 = s.reg 18 := by
    simp (config := {decide := true}) [q,basic,Instruction.step,CPU.advance,CPU.put,CPU.reg]
  refine ⟨pc,.inr ⟨[.read (s.reg 18 + 104) .double],rfl,?_⟩,?_,.inl rfl,?_,
    .inr ⟨[.write (s.reg 18 + 104) .double],?_,?_⟩,trivial⟩
  · simpa using read
  · change s.pc + 4 = _
    rw [pc,BitVec.ofNat_add,BitVec.add_assoc]; rfl
  · change s.pc + 4 + 2 = _
    rw [pc,BitVec.ofNat_add,BitVec.add_assoc,BitVec.add_assoc]; rfl
  · change [Access.fetch q.pc 4,.write (q.reg 18 + 104) .double] = _
    rw [same]; rfl
  · simpa using write

theorem adjust_effect (up : Bool) (s : CPU) :
    let t := execute (adjust up) s
    t.pc = s.pc + 10 ∧ t.mem = s.mem.write64 (s.reg 18 + 104)
      (adjustWord up (s.mem.read64 (s.reg 18 + 104))) ∧
    ∀ r, r ≠ 5 → t.reg r = s.reg r := by
  refine ⟨?_,?_,?_⟩
  · change s.pc + 4 + 2 + 4 = _
    simp [BitVec.add_assoc]
  · cases up <;> simp (config := {decide := true}) [execute,adjust,basic,Instruction.step,
      CPU.advance,CPU.put,CPU.reg,CPU.write,Width.load,Width.store,adjustWord,BitVec.sub_eq_add_neg]
  · intro r hr
    have ne : 5 ≠ r.toNat := by
      intro h
      exact hr (BitVec.eq_of_toNat_eq h.symm)
    simp [execute,adjust,basic,Instruction.step,CPU.advance,CPU.put,CPU.reg,CPU.write,
      ne]

theorem adjust_bytes (up : Bool) (s : CPU) (seq : UInt64)
    (initial : Sequence (stateAt s.mem (s.reg 18)) seq) :
    Same (stateAt (execute (adjust up) s).mem (s.reg 18))
      (writeSeq (if up then seq+1 else seq-1) (stateAt s.mem (s.reg 18))) := by
  rw [(adjust_effect up s).2.1]
  exact adjust_sequence up initial

end Discv5.RecordChange.RISCV64
