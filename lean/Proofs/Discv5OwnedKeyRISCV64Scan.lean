import Proofs.Discv5OwnedKeyRISCV64Probe

namespace Discv5.OwnedKey.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement)

set_option Elab.async false
set_option linter.unusedSimpArgs false

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

def candidate (i : Nat) : Candidate := ⟨i % 6, Nat.mod_lt _ (by decide)⟩

def scanTrace (p : Placement) (s : Machine) (base : Address) (index : Nat) : Nat → List Access
  | 0 => [event base 32]
  | n + 1 =>
    probeTrace s base (candidate index) ++
      if hit p s (candidate index) then []
      else [event base 29, event base 30, event base 31] ++ scanTrace p s base (index + 1) n

def scanHit (p : Placement) (s : Machine) (index : Nat) : Nat → Bool
  | 0 => false
  | n + 1 => hit p s (candidate index) || scanHit p s (index + 1) n

theorem result_scan (p : Placement) (s : Machine) : result p s = if scanHit p s 0 6 then 1 else 0 := by
  unfold result reference
  rw [← keys_match_table]
  rfl

private theorem shift_row (base : Address) (i : Nat) :
    rowAddress base i + 2#64 = rowAddress base (i + 1) := by
  unfold rowAddress
  rw [BitVec.add_assoc, show 2#64 = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_add]
  congr 2

private theorem decrement_value (remaining : Nat) :
    BitVec.ofNat 64 (remaining + 1) + (-1#64) = BitVec.ofNat 64 remaining := by
  rw [← BitVec.sub_eq_add_neg, BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

private theorem advance_scan {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) {index remaining : Nat}
    (bound : index + (remaining + 1) ≤ 6) (ready : LoopState p initial base 29 s index (remaining + 1)) :
    ∃ t, Replay base (link initial) s [event base 29, event base 30, event base 31] t ∧
      LoopState p initial base (if remaining = 0 then 32 else 19) t (index + 1) remaining := by
  obtain ⟨h29, c30⟩ := ready.cursor.addAt (j := 30) entry .x19 .x19 (rowAddress base index) 2
    (by simpa (config := {decide := true}) only [prepared, Gpr.read, read_put_other] using ready.row) rfl rfl
  obtain ⟨h30, c31⟩ := c30.addAt (j := 31) entry .x20 .x20 (BitVec.ofNat 64 (remaining + 1)) (-1)
    (by simpa (config := {decide := true}) only [prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other] using ready.count) rfl rfl
  let u := writeAdvance base 29 s .x19 (rowAddress base index + 2#64) (sitePC base 30)
  let v := writeAdvance base 30 u .x20 (BitVec.ofNat 64 (remaining + 1) + (-1#64)) (sitePC base 31)
  have at31 : Cursor p initial base 31 v := c31
  have value : Gpr.read (prepared base 31 v) .x20 = some (BitVec.ofNat 64 remaining) := by
    simp (config := {decide := true}) only [v, prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other, read_put]
    exact congrArg some (decrement_value _)
  have state (j : Fin 48) (c : Cursor p initial base j (jumpTo v (sitePC base j))) :
      LoopState p initial base j (jumpTo v (sitePC base j)) (index + 1) remaining := by
    refine ⟨c, ?_, ?_, ?_, ?_⟩
    · simpa (config := {decide := true}) only [v, u, jumpTo, writeAdvance, Gpr.write, prepared, read_put_other] using ready.key
    · simpa (config := {decide := true}) only [v, u, jumpTo, writeAdvance, Gpr.write, prepared, read_put_other] using ready.length
    · simp (config := {decide := true}) only [v, u, jumpTo, writeAdvance, Gpr.write, prepared, read_put_other, read_put]
      exact congrArg some (shift_row _ _)
    · simp (config := {decide := true}) only [v, u, jumpTo, writeAdvance, Gpr.write, prepared, read_put_other, read_put]
      exact congrArg some (decrement_value _)
  by_cases last : remaining = 0
  · obtain ⟨h31, c32⟩ := at31.branchAt (j := 32) entry .x20 .zero (BitVec.ofNat 64 remaining) 0 false false (-36)
      value rfl rfl (by rw [last]; rfl) rfl
    exact ⟨_, (h29.append (h30.append h31)).raw, by simpa only [last, if_true] using state 32 c32⟩
  · have diff : BitVec.ofNat 64 remaining ≠ 0 := by
      intro eq
      have h := congrArg BitVec.toNat eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h
      exact last h
    obtain ⟨h31, c19⟩ := at31.branchAt (j := 19) entry .x20 .zero (BitVec.ofNat 64 remaining) 0 false true (-36)
      value rfl rfl (by rw [beq_eq_false_iff_ne.mpr diff]; rfl) rfl
    exact ⟨_, (h29.append (h30.append h31)).raw, by simpa only [last, if_false] using state 19 c19⟩

theorem scan {p : Placement} {initial : Machine} {base : Address} (callee : CheckedCompare) (entry : Entry p initial base) :
    ∀ remaining index s, index + (remaining + 1) ≤ 6 →
    LoopState p initial base 19 s index (remaining + 1) →
    ∃ t, Replay base (link initial) s (scanTrace p initial base index (remaining + 1)) t ∧
      Cursor p initial base 33 t ∧ t.regs.get? .x10 = some (if scanHit p initial index (remaining + 1) then 1 else 0) := by
  intro remaining
  induction remaining with
  | zero =>
    intro index s bound ready
    let i := candidate index
    have eq : i.val = index := Nat.mod_eq_of_lt (by omega)
    have ready' : LoopState p initial base 19 s i.val (0 + 1) := eq.symm ▸ ready
    obtain ⟨mid, first, result⟩ := probe callee entry i ready'
    cases h : hit p initial i
    · simp only [h, Bool.false_eq_true, if_false, eq] at result
      obtain ⟨after, advance, next⟩ := advance_scan entry bound result
      obtain ⟨exit, cursor⟩ := next.cursor.addAt (j := 33) entry .x10 .zero 0 0 rfl rfl rfl
      have path := first.append (advance.append exit.raw)
      refine ⟨_, ?_, cursor, ?_⟩
      · simpa only [scanTrace, ← show i = candidate index from rfl, h, Bool.false_eq_true, if_false,
          event, List.cons_append, List.nil_append, List.append_assoc] using path
      · simp only [scanHit, ← show i = candidate index from rfl, h, Bool.false_or, Bool.false_eq_true, if_false]
        simp only [writeAdvance, Gpr.write, read_put_other _ _ _ _ (show Register.x10 ≠ Register.PC by decide), read_put]
        rfl
    · simp only [h, if_true] at result
      refine ⟨mid, ?_, result.1, ?_⟩
      · simpa only [scanTrace, ← show i = candidate index from rfl, h, if_true, List.append_nil] using first
      · simpa only [scanHit, ← show i = candidate index from rfl, h, Bool.true_or, if_true] using result.2
  | succ n ih =>
    intro index s bound ready
    let i := candidate index
    have eq : i.val = index := Nat.mod_eq_of_lt (by omega)
    have ready' : LoopState p initial base 19 s i.val (n + 1 + 1) := eq.symm ▸ ready
    obtain ⟨mid, first, result⟩ := probe callee entry i ready'
    cases h : hit p initial i
    · simp only [h, Bool.false_eq_true, if_false, eq] at result
      obtain ⟨after, advance, next⟩ := advance_scan entry bound result
      obtain ⟨t, rest, cursor, value⟩ := ih (index + 1) after (by omega) next
      have path := first.append (advance.append rest)
      refine ⟨t, ?_, cursor, ?_⟩
      · simpa only [scanTrace, ← show i = candidate index from rfl, h, Bool.false_eq_true, if_false,
          List.append_assoc] using path
      · simpa only [scanHit, ← show i = candidate index from rfl, h, Bool.false_or] using value
    · simp only [h, if_true] at result
      refine ⟨mid, ?_, result.1, ?_⟩
      · simpa only [scanTrace, ← show i = candidate index from rfl, h, if_true, List.append_nil] using first
      · simpa only [scanHit, ← show i = candidate index from rfl, h, Bool.true_or, if_true] using result.2

end Discv5.OwnedKey.RISCV64
