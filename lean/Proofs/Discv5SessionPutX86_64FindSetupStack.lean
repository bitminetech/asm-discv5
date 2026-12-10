import Proofs.Discv5SessionPutX86_64SetupStack
namespace Discv5.SessionFind.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress spill_one_less)
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

theorem put_prepare_prefix_stack {a : Authority} {s u : Cpu} {events : List Access}
    (entry : Entry a s) (segment : Replay s.rip (continuation s) s events u) (short : events.length ≤ 13) :
    s.regs.rsp.toNat - 64 ≤ u.regs.rsp.toNat ∧ u.regs.rsp.toNat ≤ s.regs.rsp.toNat + 8 := by
  have lower := entry.stackLower
  by_cases early : events.length ≤ 6
  · rw [put_prologue_prefix entry segment early]; omega
  have c6 : Cursor s 6 (afterPush s 6) := ⟨rfl, entry.running, StackFrame.initial entry, rfl⟩
  obtain ⟨h6, c7⟩ := c6.arithmeticAt (j := 7) entry .sub (Or.inr rfl) .rsp 8 4 rfl rfl
  obtain ⟨h7, c8⟩ := c7.moveAt (j := 8) entry .r15 .rdi 3 rfl rfl
  obtain ⟨h8, c9⟩ := c8.moveAt (j := 9) entry .rbx .rsi 3 rfl rfl
  obtain ⟨h9, c10⟩ := c9.moveAt (j := 10) entry .rbp .rdx 3 rfl rfl
  obtain ⟨h10, c11⟩ := c10.loadAt (j := 11) entry .r12 .r15 8 4 rfl rfl
  obtain ⟨h11, c12⟩ := c11.arithmeticAt (j := 12) entry .add (Or.inl rfl) .r12 0x30db0 7 rfl rfl
  obtain ⟨h12, c13⟩ := c12.immAt (j := 13) entry .r13 256 6 rfl rfl
  have p6 := pushes entry 6 (by omega)
  have p7 := p6.append h6
  have p8 := p7.append h7
  have p9 := p8.append h8
  have p10 := p9.append h9
  have p11 := p10.append h10
  have p12 := p11.append h11
  have p13 := p12.append h12
  have size : events.length = 7 ∨ events.length = 8 ∨ events.length = 9 ∨ events.length = 10 ∨
      events.length = 11 ∨ events.length = 12 ∨ events.length = 13 := by omega
  have nat7 := slot_nat entry (n := 7) (by omega)
  rcases size with n | n | n | n | n | n | n
  · have same := (segment.same_length_put p7 (by simp [n, put_prologue_length])).1
    rw [same]
    simp only [arithmetic, movePC, afterPush, Regs.set, Regs.get, reduceCtorEq, if_false, if_true]
    change s.regs.rsp.toNat - 64 ≤ (spillAddress s 6 - 8#64).toNat ∧ (spillAddress s 6 - 8#64).toNat ≤ s.regs.rsp.toNat + 8
    rw [spill_one_less, nat7]
    omega
  · have same := (segment.same_length_put p8 (by simp [n, put_prologue_length])).1
    rw [same]
    simp only [arithmetic, movePC, afterPush, Regs.set, Regs.get, reduceCtorEq, if_false, if_true]
    change s.regs.rsp.toNat - 64 ≤ (spillAddress s 6 - 8#64).toNat ∧ (spillAddress s 6 - 8#64).toNat ≤ s.regs.rsp.toNat + 8
    rw [spill_one_less, nat7]
    omega
  · have same := (segment.same_length_put p9 (by simp [n, put_prologue_length])).1
    rw [same]
    simp only [arithmetic, movePC, afterPush, Regs.set, Regs.get, reduceCtorEq, if_false, if_true]
    change s.regs.rsp.toNat - 64 ≤ (spillAddress s 6 - 8#64).toNat ∧ (spillAddress s 6 - 8#64).toNat ≤ s.regs.rsp.toNat + 8
    rw [spill_one_less, nat7]
    omega
  · have same := (segment.same_length_put p10 (by simp [n, put_prologue_length])).1
    rw [same]
    simp only [arithmetic, movePC, afterPush, Regs.set, Regs.get, reduceCtorEq, if_false, if_true]
    change s.regs.rsp.toNat - 64 ≤ (spillAddress s 6 - 8#64).toNat ∧ (spillAddress s 6 - 8#64).toNat ≤ s.regs.rsp.toNat + 8
    rw [spill_one_less, nat7]
    omega
  · have same := (segment.same_length_put p11 (by simp [n, put_prologue_length])).1
    rw [same]
    simp only [arithmetic, movePC, afterPush, Regs.set, Regs.get, reduceCtorEq, if_false, if_true]
    change s.regs.rsp.toNat - 64 ≤ (spillAddress s 6 - 8#64).toNat ∧ (spillAddress s 6 - 8#64).toNat ≤ s.regs.rsp.toNat + 8
    rw [spill_one_less, nat7]
    omega
  · have same := (segment.same_length_put p12 (by simp [n, put_prologue_length])).1
    rw [same]
    simp only [arithmetic, movePC, afterPush, Regs.set, Regs.get, reduceCtorEq, if_false, if_true]
    change s.regs.rsp.toNat - 64 ≤ (spillAddress s 6 - 8#64).toNat ∧ (spillAddress s 6 - 8#64).toNat ≤ s.regs.rsp.toNat + 8
    rw [spill_one_less, nat7]
    omega
  · have same := (segment.same_length_put p13 (by simp [n, put_prologue_length])).1
    rw [same]
    simp only [arithmetic, movePC, afterPush, Regs.set, Regs.get, reduceCtorEq, if_false, if_true]
    change s.regs.rsp.toNat - 64 ≤ (spillAddress s 6 - 8#64).toNat ∧ (spillAddress s 6 - 8#64).toNat ≤ s.regs.rsp.toNat + 8
    rw [spill_one_less, nat7]
    omega
end Discv5.SessionFind.X86_64
