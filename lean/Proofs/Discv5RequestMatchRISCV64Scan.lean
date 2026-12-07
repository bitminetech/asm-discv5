import Proofs.Discv5RequestMatchRISCV64Probe

namespace Discv5.RequestMatch.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement)

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

def scanTrace (p : Placement) (s : Machine) (base : Address) (index : Nat) : Nat → List Access
  | 0 => [event base 44]
  | count + 1 =>
    probeTrace p s base index ++
      if qualifies (query p s) (slotData p s index) then [event base 39, event base 40]
      else [event base 41, event base 42, event base 43] ++ scanTrace p s base (index + 1) count

def addressResult (p : Placement) (s : Machine) (result : Option Nat) : Address :=
  (result.map (slotAddress (table p s))).getD 0

private theorem shift_slot (base : Address) (index : Nat) :
    slotAddress base index + 152#64 = slotAddress base (index + 1) := by
  unfold slotAddress slotSize
  rw [BitVec.add_assoc, show 152#64 = BitVec.ofNat 64 152 from rfl, ← BitVec.ofNat_add, Nat.add_mul]

private theorem decrement_value (remaining : Nat) :
    BitVec.ofNat 64 (remaining + 1) + (-1#64) = BitVec.ofNat 64 remaining := by
  rw [← BitVec.sub_eq_add_neg, BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

private theorem advanceScan {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) {index remaining : Nat}
    (bound : index + (remaining + 1) ≤ slotCount) (ready : LoopState p initial base 41 s index (remaining + 1)) :
    ∃ t, Replay base (link initial) s [event base 41, event base 42, event base 43] t ∧
      LoopState p initial base (if remaining = 0 then 44 else 23) t (index + 1) remaining := by
  let slot := slotAddress (table p initial) index
  let n := BitVec.ofNat 64 (remaining + 1)
  have addrKnown : Gpr.read (prepared base 41 s) .x20 = some slot :=
    (read_put_other _ _ _ _ (by decide)).trans ready.slot
  obtain ⟨h30, c31⟩ := ready.cursor.addAt (j := 42) entry .x20 .x20 slot 152 addrKnown rfl rfl
  let x := writeAdvance base 41 s .x20 (slot + 152#64) (sitePC base 42)
  have known : Gpr.read (prepared base 42 x) .x21 = some n := by
    simpa (config := {decide := true}) only [Gpr.read, x, writeAdvance, prepared, Gpr.write, read_put_other] using ready.count
  obtain ⟨h31, c32⟩ := c31.addAt (j := 43) entry .x21 .x21 n (-1) known rfl rfl
  let y := writeAdvance base 42 x .x21 (n + (-1#64)) (sitePC base 43)
  have hasCounter : Gpr.read (prepared base 43 y) .x21 = some (BitVec.ofNat 64 remaining) := by
    simp (config := {decide := true}) only [Gpr.read, y, writeAdvance, Gpr.write, prepared, read_put_other, read_put]
    rw [show n + (-1#64) = BitVec.ofNat 64 remaining from decrement_value remaining]
  have keptNeedle : y.regs.get? .x9 = some (nodeId initial) := by
    simpa (config := {decide := true}) only [y, x, Gpr.write, writeAdvance, prepared, read_put_other] using ready.needle
  have nextSlot : y.regs.get? .x20 = some (slotAddress (table p initial) (index + 1)) := by
    simp (config := {decide := true}) only [y, x, Gpr.write, writeAdvance, prepared, read_put_other, read_put,
      slot, shift_slot]
  have remains : y.regs.get? .x21 = some (BitVec.ofNat 64 remaining) := by
    simpa (config := {decide := true}) only [Gpr.read, prepared, read_put_other] using hasCounter
  have keepInputs (r : Register) (notSlot : r ≠ .x20) (notCount : r ≠ .x21)
      (notPC : r ≠ .PC) (notNext : r ≠ .nextPC) :
      y.regs.get? r = s.regs.get? r := by
    simp only [y, x, writeAdvance, Gpr.write, prepared]
    rw [read_put_other _ _ _ _ notPC, read_put_other _ _ _ _ notCount, read_put_other _ _ _ _ notNext,
      read_put_other _ _ _ _ notPC, read_put_other _ _ _ _ notSlot, read_put_other _ _ _ _ notNext]
  have keepRequests := (keepInputs .x18 (by decide) (by decide) (by decide) (by decide)).trans ready.requestId
  have keepKinds := (keepInputs .x19 (by decide) (by decide) (by decide) (by decide)).trans ready.kind
  have keepScratch := (keepInputs .x26 (by decide) (by decide) (by decide) (by decide)).trans ready.scratch
  by_cases last : remaining = 0
  · have test : ((BitVec.ofNat 64 remaining == 0#64) == false) = false := by rw [last]; rfl
    obtain ⟨h32, c33⟩ := c32.branchAt (j := 44) entry .x21 .zero _ 0 false false (-66) hasCounter rfl rfl test rfl
    refine ⟨_, (h30.append (h31.append h32)).raw, ?_⟩
    rw [if_pos last]
    exact ⟨c33,
      (read_put_other _ _ _ _ (by decide)).trans ((read_put_other _ _ _ _ (by decide)).trans keptNeedle),
      (read_put_other _ _ _ _ (by decide)).trans ((read_put_other _ _ _ _ (by decide)).trans keepRequests),
      (read_put_other _ _ _ _ (by decide)).trans ((read_put_other _ _ _ _ (by decide)).trans keepKinds),
      (read_put_other _ _ _ _ (by decide)).trans ((read_put_other _ _ _ _ (by decide)).trans keepScratch),
      (read_put_other _ _ _ _ (by decide)).trans ((read_put_other _ _ _ _ (by decide)).trans nextSlot),
      (read_put_other _ _ _ _ (by decide)).trans ((read_put_other _ _ _ _ (by decide)).trans remains)⟩
  · have neq : BitVec.ofNat 64 remaining ≠ 0#64 := by
      intro eq
      have h := congrArg BitVec.toNat eq
      have small : remaining < 2^64 := by unfold slotCount at bound; omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] at h
      exact last h
    have test : ((BitVec.ofNat 64 remaining == 0#64) == false) = true := by
      rw [beq_eq_false_iff_ne.mpr neq]
      rfl
    obtain ⟨h32, c21⟩ := c32.branchAt (j := 23) entry .x21 .zero _ 0 false true (-66) hasCounter rfl rfl test rfl
    refine ⟨_, (h30.append (h31.append h32)).raw, ?_⟩
    rw [if_neg last]
    exact ⟨c21,
      (read_put_other _ _ _ _ (by decide)).trans ((read_put_other _ _ _ _ (by decide)).trans keptNeedle),
      (read_put_other _ _ _ _ (by decide)).trans ((read_put_other _ _ _ _ (by decide)).trans keepRequests),
      (read_put_other _ _ _ _ (by decide)).trans ((read_put_other _ _ _ _ (by decide)).trans keepKinds),
      (read_put_other _ _ _ _ (by decide)).trans ((read_put_other _ _ _ _ (by decide)).trans keepScratch),
      (read_put_other _ _ _ _ (by decide)).trans ((read_put_other _ _ _ _ (by decide)).trans nextSlot),
      (read_put_other _ _ _ _ (by decide)).trans ((read_put_other _ _ _ _ (by decide)).trans remains)⟩

theorem scan {p : Placement} {initial : Machine} {base : Address}
    (callee : CheckedCompare) (entry : Entry p initial base) :
    ∀ remaining index s, index + (remaining + 1) ≤ slotCount →
      LoopState p initial base 23 s index (remaining + 1) →
      ∃ t, Replay base (link initial) s (scanTrace p initial base index (remaining + 1)) t ∧
        Cursor p initial base 45 t ∧
        t.regs.get? .x10 = some (addressResult p initial
          (search (slotData p initial) (query p initial) index (remaining + 1))) := by
  intro remaining
  induction remaining with
  | zero =>
    intro index s bound ready
    obtain ⟨mid, first, choice⟩ := probe callee entry (show index < slotCount by omega) ready
    cases q : qualifies (query p initial) (slotData p initial index)
    · simp only [q, Bool.false_eq_true, if_false] at choice
      obtain ⟨after, advanced, next⟩ := advanceScan entry bound choice
      obtain ⟨last, exit⟩ := next.cursor.addAt (j := 45) entry .x10 .zero 0 0 rfl rfl rfl
      refine ⟨_, ?_, exit, ?_⟩
      · simpa only [scanTrace, q, Bool.false_eq_true, if_false, List.append_nil] using first.append (advanced.append last.raw)
      · simp only [search, q, Bool.false_eq_true, if_false, addressResult]
        change (put (put (prepared base 44 after) .x10 0#64) .PC _).regs.get? .x10 = some 0#64
        rw [read_put_other _ _ _ _ (by decide), read_put]
    · simp only [q, if_pos rfl] at choice
      exact ⟨mid, by simpa only [scanTrace, q, if_pos rfl] using first, choice.1,
        by simpa [search, q, addressResult] using choice.2⟩
  | succ remaining ih =>
    intro index s bound ready
    obtain ⟨mid, first, choice⟩ := probe callee entry (show index < slotCount by omega) ready
    cases q : qualifies (query p initial) (slotData p initial index)
    · simp only [q, Bool.false_eq_true, if_false] at choice
      obtain ⟨after, advanced, next⟩ := advanceScan entry bound choice
      have nextReady : LoopState p initial base 23 after (index + 1) (remaining + 1) := by
        simpa only [show ¬remaining + 1 = 0 by omega, if_false] using next
      obtain ⟨t, last, exit, value⟩ := ih (index + 1) after (by omega) nextReady
      refine ⟨t, ?_, exit, ?_⟩
      · simpa only [scanTrace, q, Bool.false_eq_true, if_false, List.append_nil, List.append_assoc] using
          first.append (advanced.append last)
      · simpa [search, q] using value
    · simp only [q, if_pos rfl] at choice
      exact ⟨mid, by simpa only [scanTrace, q, if_pos rfl] using first, choice.1,
        by simpa [search, q, addressResult] using choice.2⟩

end Discv5.RequestMatch.RISCV64
