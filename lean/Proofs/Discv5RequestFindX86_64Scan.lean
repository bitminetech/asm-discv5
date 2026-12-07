import Proofs.Discv5RequestFindX86_64Probe

namespace Discv5.RequestFind.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress)

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

def scanTrace (s : Cpu) (index : Nat) : Nat → List Access
  | 0 => [event s.rip 25]
  | count + 1 =>
    probeTrace s index ++
      if qualifies (request s) (slotData s index) then [event s.rip 20, event s.rip 21]
      else [event s.rip 22, event s.rip 23, event s.rip 24] ++ scanTrace s (index + 1) count

def addressResult (s : Cpu) (result : Option Nat) : Address :=
  (result.map (slotAddress (table s))).getD 0

private theorem shift_slot (base : Address) (index : Nat) :
    slotAddress base index + 152#64 = slotAddress base (index + 1) := by
  unfold slotAddress slotSize
  rw [BitVec.add_assoc, show 152#64 = BitVec.ofNat 64 152 from rfl, ← BitVec.ofNat_add,
    Nat.add_mul]

private theorem decrement_value (remaining : Nat) :
    BitVec.ofNat 64 (remaining + 1) - 1#64 = BitVec.ofNat 64 remaining := by
  rw [BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

private theorem advanceScan {a : Authority} {initial s : Cpu} (entry : Entry a initial) {index remaining : Nat}
    (bound : index + (remaining + 1) ≤ slotCount) (ready : LoopState initial s 22 index (remaining + 1)) :
    ∃ t, Replay initial.rip (continuation initial) s
      [event initial.rip 22, event initial.rip 23, event initial.rip 24] t ∧
      LoopState initial t (if remaining = 0 then 25 else 12) (index + 1) remaining := by
  obtain ⟨h22, c23⟩ := ready.cursor.arithmeticAt (j := 23) entry .add (Or.inl rfl) .r12 152 7 rfl rfl
  obtain ⟨h23, c24, zf⟩ := c23.decAt (j := 24) entry .r13 rfl rfl
  let added := arithmetic s .add .r12 152 (sitePC initial.rip 23)
  let dropped := decRegister added .r13 (sitePC initial.rip 24)
  have stored : dropped.regs.r13 = BitVec.ofNat 64 remaining := by
    change s.regs.r13 - 1#64 = _
    rw [ready.count, decrement_value]
  have moved : dropped.regs.r12 = slotAddress (table initial) (index + 1) := by
    change s.regs.r12 + 152#64 = _
    rw [ready.slot, shift_slot]
  have zeroFlag : dropped.flags.zf = (BitVec.ofNat 64 (remaining + 1) == 1#64) := by
    exact zf.trans (congrArg (· == 1#64) ready.count)
  by_cases last : remaining = 0
  · have branch : Cc.ne.eval dropped.flags = false := by
      change (!dropped.flags.zf : Bool) = false
      rw [zeroFlag, last]
      rfl
    obtain ⟨h24, c25⟩ := c24.branchAt (j := 25) entry .ne (-48#64) false rfl branch rfl
    exact ⟨_, (h22.append h23).append h24, by
      rw [if_pos last]
      exact ⟨c25, ready.needle, moved, stored, ready.stack⟩⟩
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
    obtain ⟨h24, c12⟩ := c24.branchAt (j := 12) entry .ne (-48#64) true rfl branch rfl
    exact ⟨_, (h22.append h23).append h24, by
      rw [if_neg last]
      exact ⟨c12, ready.needle, moved, stored, ready.stack⟩⟩

theorem scan {a : Authority} {initial : Cpu} (callee : CheckedCompare) (entry : Entry a initial) :
    ∀ remaining index s, index + (remaining + 1) ≤ slotCount →
    LoopState initial s 12 index (remaining + 1) →
    ∃ t, Replay initial.rip (continuation initial) s (scanTrace initial index (remaining + 1)) t ∧
      Cursor initial 26 t ∧ t.regs.rsp = spillAddress initial 7 ∧
      t.regs.rax = addressResult initial (search (slotData initial) (request initial) index (remaining + 1)) := by
  intro remaining
  induction remaining with
  | zero =>
    intro index s bound ready
    obtain ⟨mid, first, result⟩ := probe callee entry (show index < slotCount by omega) ready
    cases q : qualifies (request initial) (slotData initial index)
    · simp only [q, Bool.false_eq_true, if_false] at result
      obtain ⟨after, advance, next⟩ := advanceScan entry bound result
      obtain ⟨last, exit⟩ := next.cursor.zeroAt (j := 26) entry rfl rfl
      refine ⟨_, ?_, exit, next.stack, ?_⟩
      · have path := first.append (advance.append last)
        simpa only [scanTrace, q, Bool.false_eq_true, if_false, List.append_nil] using path
      · simp only [search, q, Bool.false_eq_true, if_false, addressResult]
        rfl
    · simp only [q] at result
      have step : Replay initial.rip (continuation initial) s (scanTrace initial index (0 + 1)) mid := by
        simpa only [scanTrace, q, if_pos rfl] using first
      exact ⟨mid, step, result.1, result.2.2, by simpa [search, q, addressResult] using result.2.1⟩
  | succ remaining ih =>
    intro index s bound ready
    obtain ⟨mid, first, result⟩ := probe callee entry (show index < slotCount by omega) ready
    cases q : qualifies (request initial) (slotData initial index)
    · simp only [q, Bool.false_eq_true, if_false] at result
      obtain ⟨after, advance, next⟩ := advanceScan entry bound result
      have nextReady : LoopState initial after 12 (index + 1) (remaining + 1) := by
        simpa only [show ¬remaining + 1 = 0 by omega, if_false] using next
      obtain ⟨t, last, exit, sp, value⟩ := ih (index + 1) after (by omega) nextReady
      refine ⟨t, ?_, exit, sp, ?_⟩
      · have path := first.append (advance.append last)
        simpa only [scanTrace, q, Bool.false_eq_true, if_false, List.append_nil, List.append_assoc] using path
      · simpa [search, q] using value
    · simp only [q] at result
      exact ⟨mid, by simpa only [scanTrace, q, if_pos rfl] using first, result.1, result.2.2,
        by simpa [search, q, addressResult] using result.2.1⟩

end Discv5.RequestFind.X86_64
