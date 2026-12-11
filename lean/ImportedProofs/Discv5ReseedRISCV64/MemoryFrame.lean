import ImportedProofs.Discv5ReseedRISCV64.LocalSafety
import ImportedProofs.Discv5ReseedRISCV64.Slots

namespace Discv5.Reseed.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (address_reconstruct)

set_option maxRecDepth 14000
set_option maxHeartbeats 5000000

def writesAddress (a : Addr) : Access → Prop
  | .write base width => ∃ i < width.bytes, a = base + BitVec.ofNat 64 i
  | _ => False

theorem step_frame (i : Instruction) (s : CPU) (a : Addr)
    (apart : ∀ act ∈ i.op.accesses s, ¬writesAddress a act) :
    (i.step s).mem.cells a = s.mem.cells a := by
  rcases i with ⟨op, size⟩
  cases op
  case store w src r off =>
    let dst := s.reg r + off
    apply store_outside w s.mem dst a (s.reg src)
    by_contra outside
    have hit : (a-dst).toNat < w.bytes := by omega
    exact apart (.write dst w) (by simp [dst, Op.accesses])
      ⟨_, hit, (address_reconstruct dst a).symm⟩
  case branch => simp only [Instruction.step]; split <;> rfl
  all_goals rfl

theorem local_frame (code : List Instruction) (s : CPU) (a : Addr)
    (apart : ∀ act ∈ dataTrace code s, ¬writesAddress a act) :
    (run code s).mem.cells a = s.mem.cells a := by
  induction code generalizing s with
  | nil => rfl
  | cons i tail ih =>
    have separate (act) (member : act ∈ i.op.accesses s) : ¬writesAddress a act :=
      apart act (List.mem_append_left _ member)
    have rest (act) (member : act ∈ dataTrace tail (i.step s)) : ¬writesAddress a act :=
      apart act (List.mem_append_right _ member)
    change (run tail (i.step s)).mem.cells a = s.mem.cells a
    exact (ih _ rest).trans (step_frame i s a separate)

theorem write64_keeps_slot (m : Memory) (base : Addr) (target write : Nat) (value : Addr)
    (separated : target+8 ≤ write ∨ write+8 ≤ target)
    (fit : target+8 < 2^64 ∧ write+8 < 2^64) :
    (m.write64 (base + BitVec.ofNat 64 write) value).read64 (base + BitVec.ofNat 64 target) =
      m.read64 (base + BitVec.ofNat 64 target) := by
  apply read64_write64_apart
  intro i j same
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add] at same
  have numerical := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp same)
  have ti : target + i.val < 2^64 := by have := i.isLt; omega
  have wj : write + j.val < 2^64 := by have := j.isLt; omega
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ti, Nat.mod_eq_of_lt wj] at numerical
  have := i.isLt
  have := j.isLt
  omega

end Discv5.Reseed.RISCV64
