import Proofs.Discv5SessionPutX86_64FindSetupStack
namespace Discv5.SessionFind.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress spill_one_less)
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

theorem put_restore_prefix_stack {a : Authority} {initial s u : Cpu} {events : List Access}
    (entry : Entry a initial) (upper : initial.regs.rsp.toNat + 8 < 2^64) (c33 : Cursor initial 33 s) (sp : s.regs.rsp = spillAddress initial 7)
    (segment : Replay initial.rip (continuation initial) s events u) (short : events.length ≤ 8) :
    initial.regs.rsp.toNat - 64 ≤ u.regs.rsp.toNat ∧ u.regs.rsp.toNat ≤ initial.regs.rsp.toNat + 8 := by
  have lower := entry.stackLower
  obtain ⟨h33, c34⟩ := c33.arithmeticAt (j := 34) entry .add (Or.inl rfl) .rsp 8 4 rfl rfl
  have aligned : (arithmetic s .add .rsp 8 (sitePC initial.rip 34)).regs.rsp = spillAddress initial 6 := by
    change s.regs.rsp + 8#64 = _
    rw [sp, ← spill_one_less initial 6, BitVec.sub_add_cancel]
  obtain ⟨h34, c35⟩ := c34.popAt (j := 35) entry 5 (by decide) aligned 2 rfl rfl
  obtain ⟨h35, c36⟩ := c35.popAt (j := 36) entry 4 (by decide) rfl 2 rfl rfl
  obtain ⟨h36, c37⟩ := c36.popAt (j := 37) entry 3 (by decide) rfl 2 rfl rfl
  obtain ⟨h37, c38⟩ := c37.popAt (j := 38) entry 2 (by decide) rfl 2 rfl rfl
  obtain ⟨h38, c39⟩ := c38.popAt (j := 39) entry 1 (by decide) rfl 1 rfl rfl
  obtain ⟨h39, c40⟩ := c39.popAt (j := 40) entry 0 (by decide) rfl 1 rfl rfl
  obtain ⟨t, full, pc, tsp, result, saved, ambient, frame⟩ := restore entry c33 sp
  have p1 := h33
  have p2 := p1.append h34
  have p3 := p2.append h35
  have p4 := p3.append h36
  have p5 := p4.append h37
  have p6 := p5.append h38
  have p7 := p6.append h39
  have size : events.length = 0 ∨ events.length = 1 ∨ events.length = 2 ∨ events.length = 3 ∨
      events.length = 4 ∨ events.length = 5 ∨ events.length = 6 ∨ events.length = 7 ∨ events.length = 8 := by omega
  rcases size with n | n | n | n | n | n | n | n | n
  · have same := (segment.same_length_put (.done s) (by simpa using n)).1
    rw [same, sp, slot_nat entry (n := 7) (by omega)]; omega
  · have same := (segment.same_length_put p1 (by simp [n])).1
    rw [same, aligned, slot_nat entry (n := 6) (by omega)]; omega
  · have same := (segment.same_length_put p2 (by simp [n])).1
    rw [same]
    change initial.regs.rsp.toNat - 64 ≤ (spillAddress initial 5).toNat ∧ (spillAddress initial 5).toNat ≤ initial.regs.rsp.toNat + 8
    rw [slot_nat entry (n := 5) (by omega)]
    omega
  · have same := (segment.same_length_put p3 (by simp [n])).1
    rw [same]
    change initial.regs.rsp.toNat - 64 ≤ (spillAddress initial 4).toNat ∧ (spillAddress initial 4).toNat ≤ initial.regs.rsp.toNat + 8
    rw [slot_nat entry (n := 4) (by omega)]
    omega
  · have same := (segment.same_length_put p4 (by simp [n])).1
    rw [same]
    change initial.regs.rsp.toNat - 64 ≤ (spillAddress initial 3).toNat ∧ (spillAddress initial 3).toNat ≤ initial.regs.rsp.toNat + 8
    rw [slot_nat entry (n := 3) (by omega)]
    omega
  · have same := (segment.same_length_put p5 (by simp [n])).1
    rw [same]
    change initial.regs.rsp.toNat - 64 ≤ (spillAddress initial 2).toNat ∧ (spillAddress initial 2).toNat ≤ initial.regs.rsp.toNat + 8
    rw [slot_nat entry (n := 2) (by omega)]
    omega
  · have same := (segment.same_length_put p6 (by simp [n])).1
    rw [same]
    change initial.regs.rsp.toNat - 64 ≤ (spillAddress initial 1).toNat ∧ (spillAddress initial 1).toNat ≤ initial.regs.rsp.toNat + 8
    rw [slot_nat entry (n := 1) (by omega)]
    omega
  · have same := (segment.same_length_put p7 (by simp [n])).1
    rw [same]
    change initial.regs.rsp.toNat - 64 ≤ (spillAddress initial 0).toNat ∧ (spillAddress initial 0).toNat ≤ initial.regs.rsp.toNat + 8
    rw [slot_nat entry (n := 0) (by omega)]
    omega
  · have same := (segment.same_length_put full (by simp [n, restoreTrace])).1
    rw [same, tsp, BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat, show 8 % 2^64 = 8 by decide, Nat.mod_eq_of_lt upper]
    omega
end Discv5.SessionFind.X86_64
