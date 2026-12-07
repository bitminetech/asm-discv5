import Proofs.Discv5ChallengeFindRISCV64Expiry

namespace Discv5.ChallengeFind.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement)

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

private theorem shift_slot (base : Address) (index : Nat) :
    slotAddress base index + 136#64 = slotAddress base (index + 1) := by
  unfold slotAddress slotSize
  rw [BitVec.add_assoc, show 136#64 = BitVec.ofNat 64 136 from rfl, ← BitVec.ofNat_add, Nat.add_mul]

private theorem decrement_value (remaining : Nat) :
    BitVec.ofNat 64 (remaining + 1) + (-1#64) = BitVec.ofNat 64 remaining := by
  rw [← BitVec.sub_eq_add_neg, BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

theorem advanceScan {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) {index remaining : Nat}
    (bound : index + (remaining + 1) ≤ slotCount) (ready : LoopState p initial base 55 s index (remaining + 1)) :
    ∃ t, BodyReplay base (link initial) s [event base 55, event base 56, event base 57] t ∧
      LoopState p initial base (if remaining = 0 then 58 else 26) t (index + 1) remaining ∧
      t.mem = s.mem ∧ t.regs.get? .x22 = s.regs.get? .x22 := by
  let slot := slotAddress (table p initial) index
  let n := BitVec.ofNat 64 (remaining + 1)
  have addrKnown : Gpr.read (prepared base 55 s) .x20 = some slot :=
    (read_put_other _ _ _ _ (by decide)).trans ready.slot
  obtain ⟨h55, c56⟩ := ready.cursor.addAt (j := 56) entry .x20 .x20 slot 136 addrKnown rfl rfl
  let x := writeAdvance base 55 s .x20 (slot + 136#64) (sitePC base 56)
  have known : Gpr.read (prepared base 56 x) .x21 = some n := by
    simpa (config := {decide := true}) only [Gpr.read, x, writeAdvance, prepared, Gpr.write, read_put_other] using ready.count
  obtain ⟨h56, c57⟩ := c56.addAt (j := 57) entry .x21 .x21 n (-1) known rfl rfl
  let y := writeAdvance base 56 x .x21 (n + (-1#64)) (sitePC base 57)
  have hasCounter : Gpr.read (prepared base 57 y) .x21 = some (BitVec.ofNat 64 remaining) := by
    simp (config := {decide := true}) only [Gpr.read, y, writeAdvance, Gpr.write, prepared, read_put_other, read_put]
    rw [show n + (-1#64) = BitVec.ofNat 64 remaining from decrement_value remaining]
  have keptNeedle : y.regs.get? .x9 = some (needle initial) := by
    simpa (config := {decide := true}) only [y, x, Gpr.write, writeAdvance, prepared, read_put_other] using ready.needle
  have keptEndpoint : y.regs.get? .x18 = some (endpoint initial) := by
    simpa (config := {decide := true}) only [y, x, Gpr.write, writeAdvance, prepared, read_put_other] using ready.endpoint
  have nextSlot : y.regs.get? .x20 = some (slotAddress (table p initial) (index + 1)) := by
    simp (config := {decide := true}) only [y, x, Gpr.write, writeAdvance, prepared, read_put_other, read_put,
      slot, shift_slot]
  have remains : y.regs.get? .x21 = some (BitVec.ofNat 64 remaining) := by
    simpa (config := {decide := true}) only [Gpr.read, prepared, read_put_other] using hasCounter
  have clock := ready.clock
  have fallback := ready.fallback
  have keptClock : y.regs.get? .x23 = some (RISCV64.clock p initial + 1#64) := by
    simpa (config := {decide := true}) only [y, x, Gpr.write, writeAdvance, prepared, read_put_other] using clock
  have keptFallback : y.regs.get? .x19 = some (any initial) := by
    simpa (config := {decide := true}) only [y, x, Gpr.write, writeAdvance, prepared, read_put_other] using fallback
  by_cases last : remaining = 0
  · have test : ((BitVec.ofNat 64 remaining == 0#64) == false) = false := by rw [last]; rfl
    obtain ⟨h57, c58⟩ := c57.branchAt (j := 58) entry .x21 _ false false (-100) hasCounter rfl test rfl
    refine ⟨_, (h55.append (h56.append h57)), ?_⟩
    rw [if_pos last]
    refine ⟨⟨c58,
      (read_put_other _ _ _ _ (by decide)).trans ((read_put_other _ _ _ _ (by decide)).trans keptNeedle),
      (read_put_other _ _ _ _ (by decide)).trans ((read_put_other _ _ _ _ (by decide)).trans keptEndpoint),
      (read_put_other _ _ _ _ (by decide)).trans ((read_put_other _ _ _ _ (by decide)).trans nextSlot),
      (read_put_other _ _ _ _ (by decide)).trans ((read_put_other _ _ _ _ (by decide)).trans remains),
      (read_put_other _ _ _ _ (by decide)).trans ((read_put_other _ _ _ _ (by decide)).trans keptClock),
      (read_put_other _ _ _ _ (by decide)).trans ((read_put_other _ _ _ _ (by decide)).trans keptFallback)⟩, rfl, ?_⟩
    simp (config := {decide := true}) only [jumpTo, y, x, writeAdvance, Gpr.write, prepared, read_put_other]
  · have neq : BitVec.ofNat 64 remaining ≠ 0#64 := by
      intro eq
      have h := congrArg BitVec.toNat eq
      have small : remaining < 2^64 := by unfold slotCount at bound; omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] at h
      exact last h
    have test : ((BitVec.ofNat 64 remaining == 0#64) == false) = true := by
      rw [beq_eq_false_iff_ne.mpr neq]
      rfl
    obtain ⟨h57, c26⟩ := c57.branchAt (j := 26) entry .x21 _ false true (-100) hasCounter rfl test rfl
    refine ⟨_, (h55.append (h56.append h57)), ?_⟩
    rw [if_neg last]
    refine ⟨⟨c26,
      (read_put_other _ _ _ _ (by decide)).trans ((read_put_other _ _ _ _ (by decide)).trans keptNeedle),
      (read_put_other _ _ _ _ (by decide)).trans ((read_put_other _ _ _ _ (by decide)).trans keptEndpoint),
      (read_put_other _ _ _ _ (by decide)).trans ((read_put_other _ _ _ _ (by decide)).trans nextSlot),
      (read_put_other _ _ _ _ (by decide)).trans ((read_put_other _ _ _ _ (by decide)).trans remains),
      (read_put_other _ _ _ _ (by decide)).trans ((read_put_other _ _ _ _ (by decide)).trans keptClock),
      (read_put_other _ _ _ _ (by decide)).trans ((read_put_other _ _ _ _ (by decide)).trans keptFallback)⟩, rfl, ?_⟩
    simp (config := {decide := true}) only [jumpTo, y, x, writeAdvance, Gpr.write, prepared, read_put_other]

end Discv5.ChallengeFind.RISCV64
