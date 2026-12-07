import Proofs.Discv5SessionFindX86_64Probe

namespace Discv5.SessionFind.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress)

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

def scanTrace (s : Cpu) (index : Nat) : Nat → List Access
  | 0 => [event s.rip 32]
  | count + 1 =>
    probeTrace s index ++
      if qualifies (request s) (endpointBytes s) (slotData s index) then [event s.rip 27, event s.rip 28]
      else [event s.rip 29, event s.rip 30, event s.rip 31] ++ scanTrace s (index + 1) count

def addressResult (s : Cpu) (result : Option Nat) : Address :=
  (result.map (slotAddress (table s))).getD 0

private theorem shift_slot (base : Address) (index : Nat) :
    slotAddress base index + 112#64 = slotAddress base (index + 1) := by
  unfold slotAddress slotSize
  rw [BitVec.add_assoc, show 112#64 = BitVec.ofNat 64 112 from rfl, ← BitVec.ofNat_add,
    Nat.add_mul]

private theorem decrement_value (remaining : Nat) :
    BitVec.ofNat 64 (remaining + 1) - 1#64 = BitVec.ofNat 64 remaining := by
  rw [BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

private theorem advanceScan {a : Authority} {initial s : Cpu} (entry : Entry a initial) {index remaining : Nat}
    (bound : index + (remaining + 1) ≤ slotCount) (ready : LoopState initial s 29 index (remaining + 1)) :
    ∃ t, Replay initial.rip (continuation initial) s
      [event initial.rip 29, event initial.rip 30, event initial.rip 31] t ∧
      LoopState initial t (if remaining = 0 then 32 else 13) (index + 1) remaining := by
  obtain ⟨h29, c30⟩ := ready.cursor.arithmeticAt (j := 30) entry .add (Or.inl rfl) .r12 112 4 rfl rfl
  obtain ⟨h30, c31, zf⟩ := c30.decAt (j := 31) entry .r13 rfl rfl
  let added := arithmetic s .add .r12 112 (sitePC initial.rip 30)
  let dropped := decRegister added .r13 (sitePC initial.rip 31)
  have stored : dropped.regs.r13 = BitVec.ofNat 64 remaining := by
    change s.regs.r13 - 1#64 = _
    rw [ready.count, decrement_value]
  have moved : dropped.regs.r12 = slotAddress (table initial) (index + 1) := by
    change s.regs.r12 + 112#64 = _
    rw [ready.slot, shift_slot]
  have zeroFlag : dropped.flags.zf = (BitVec.ofNat 64 (remaining + 1) == 1#64) := by
    exact zf.trans (congrArg (· == 1#64) ready.count)
  by_cases last : remaining = 0
  · have branch : Cc.ne.eval dropped.flags = false := by
      change (!dropped.flags.zf : Bool) = false
      rw [zeroFlag, last]
      rfl
    obtain ⟨h31, c32⟩ := c31.branchAt (j := 32) entry .ne (-66#64) false rfl branch rfl
    exact ⟨_, (h29.append h30).append h31, by
      rw [if_pos last]
      exact ⟨c32, ready.needle, ready.endpoint, moved, stored, ready.stack⟩⟩
  · have diff (eq : BitVec.ofNat 64 (remaining + 1) = 1#64) : False := by
      have h := congrArg BitVec.toNat eq
      have small : remaining + 1 < 2^64 := by unfold slotCount at bound; omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] at h
      change remaining + 1 = 1 at h
      exact last (by omega)
    have branch : Cc.ne.eval dropped.flags = true := by
      change (!dropped.flags.zf : Bool) = true
      rw [zeroFlag, beq_eq_false_iff_ne.mpr diff]
      rfl
    obtain ⟨h31, c13⟩ := c31.branchAt (j := 13) entry .ne (-66#64) true rfl branch rfl
    exact ⟨_, (h29.append h30).append h31, by
      rw [if_neg last]
      exact ⟨c13, ready.needle, ready.endpoint, moved, stored, ready.stack⟩⟩

theorem scan {a : Authority} {initial : Cpu} (callee : CheckedCompare) (entry : Entry a initial) :
    ∀ remaining index s, index + (remaining + 1) ≤ slotCount →
    LoopState initial s 13 index (remaining + 1) →
    ∃ t, Replay initial.rip (continuation initial) s (scanTrace initial index (remaining + 1)) t ∧
      Cursor initial 33 t ∧ t.regs.rsp = spillAddress initial 7 ∧
      t.regs.rax = addressResult initial (search (slotData initial) (request initial) (endpointBytes initial) index (remaining + 1)) := by
  intro remaining
  induction remaining with
  | zero =>
    intro index s bound ready
    obtain ⟨mid, first, result⟩ := probe callee entry (show index < slotCount by omega) ready
    cases q : qualifies (request initial) (endpointBytes initial) (slotData initial index)
    · simp only [q, Bool.false_eq_true, if_false] at result
      obtain ⟨after, advance, next⟩ := advanceScan entry bound result
      obtain ⟨last, exit⟩ := next.cursor.zeroAt (j := 33) entry rfl rfl
      refine ⟨_, ?_, exit, next.stack, ?_⟩
      · have path := first.append (advance.append last)
        simpa only [scanTrace, q, Bool.false_eq_true, if_false, List.append_nil] using path
      · simp only [search, q, Bool.false_eq_true, if_false, addressResult]
        rfl
    · simp only [q] at result
      have step : Replay initial.rip (continuation initial) s (scanTrace initial index (0 + 1)) mid := by
        simpa only [scanTrace, q, if_pos rfl] using first
      exact ⟨mid, step, result.1, result.2.1, by simpa [search, q, addressResult] using result.2.2⟩
  | succ remaining ih =>
    intro index s bound ready
    obtain ⟨mid, first, result⟩ := probe callee entry (show index < slotCount by omega) ready
    cases q : qualifies (request initial) (endpointBytes initial) (slotData initial index)
    · simp only [q, Bool.false_eq_true, if_false] at result
      obtain ⟨after, advance, next⟩ := advanceScan entry bound result
      have nextReady : LoopState initial after 13 (index + 1) (remaining + 1) := by
        simpa only [show ¬remaining + 1 = 0 by omega, if_false] using next
      obtain ⟨t, last, exit, sp, value⟩ := ih (index + 1) after (by omega) nextReady
      refine ⟨t, ?_, exit, sp, ?_⟩
      · have path := first.append (advance.append last)
        simpa only [scanTrace, q, Bool.false_eq_true, if_false, List.append_nil, List.append_assoc] using path
      · simpa [search, q] using value
    · simp only [q] at result
      exact ⟨mid, by simpa only [scanTrace, q, if_pos rfl] using first, result.1, result.2.1,
        by simpa [search, q, addressResult] using result.2.2⟩

end Discv5.SessionFind.X86_64
