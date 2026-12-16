import Proofs.Discv5NodesRecordX86_64Select

namespace Discv5.NodesRecord.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (spillAddress spillRegister spills continuation)
open Discv5.Bucket.X86_64 (writeN_outside read_word_unchanged)

set_option maxRecDepth 17000
set_option maxHeartbeats 2000000

/-- The three words at the bottom of the frame are locals. The record length
spill occupies the first of them and cannot overlap any of the six pushes. -/
theorem saved_not_local {s : Cpu} (entry : SaveEntry s) {n : Nat} (positive : 0 < n)
    (bound : n ≤ 6) {i j : Nat} (hi : i < 8) (hj : j < 8) :
    spillAddress s n + BitVec.ofNat 64 i ≠ (stack s).base + BitVec.ofNat 64 j := by
  have low := entry.stackLower
  have upper := s.regs.rsp.isLt
  have base : (stack s).base.toNat = s.regs.rsp.toNat - 72 := BitVec.toNat_sub_of_le low
  intro eq
  have h := congrArg BitVec.toNat eq
  rw [BitVec.toNat_add,BitVec.toNat_add,base,slot_nat entry (by omega),BitVec.toNat_ofNat,
    BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show i < 2^64 by omega),Nat.mod_eq_of_lt (show j < 2^64 by omega),
    Nat.mod_eq_of_lt (show s.regs.rsp.toNat - 8*n + i < 2^64 by omega),
    Nat.mod_eq_of_lt (show s.regs.rsp.toNat - 72 + j < 2^64 by omega)] at h
  omega

theorem saved_recovered {s : Cpu} {m : Mem} {size : Address} (entry : SaveEntry s)
    (same : ∀ a, (stack s).Contains a → m.read a = (savedMemory s size).read a)
    (link : ∀ j < 8, m.read (s.regs.rsp + BitVec.ofNat 64 j) =
      s.mem.read (s.regs.rsp + BitVec.ofNat 64 j)) :
    (∀ i < 6, m.readSize .q (spillAddress s (i+1)) = s.regs.get (spillRegister i)) ∧
    m.readSize .q s.regs.rsp = continuation s := by
  constructor
  case right => exact read_word_unchanged _ link
  intro i hi
  apply Eq.trans _ (saved_word entry 6 (by decide) hi)
  apply read_word_unchanged
  intro j hj
  rw [same _ (slot_inside entry (by omega : 0 < i+1) (by omega) hj)]
  apply writeN_outside
  intro k hk
  exact saved_not_local entry (by omega : 0 < i+1) (by omega) hj hk

theorem return_outside {l : Layout} {s : Cpu} (v : l.Valid) (h : HeaderEntry l s)
    (j : Nat) (hj : j < 8) : ¬l.stack.Contains (s.regs.rsp + BitVec.ofNat 64 j) := by
  have low := v.stackRoom
  have fit := h.linkExtent
  have base : l.stack.base.toNat = l.sp.toNat - depth l.target := OnAddNode.below_base low
  intro hit
  have hi : (s.regs.rsp + BitVec.ofNat 64 j).toNat < l.stack.base.toNat + depth l.target := hit.2
  rw [base,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega),h.sp] at hi
  omega

end Discv5.NodesRecord.X86_64
