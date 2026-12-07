import Proofs.Discv5OwnedKeyX86_64Probe

namespace Discv5.OwnedKey.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress)

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

def candidate (i : Nat) : Candidate := ⟨i % 6, Nat.mod_lt _ (by decide)⟩

def scanTrace (s : Cpu) (index : Nat) : Nat → List Access
  | 0 => [event s.rip 25]
  | n + 1 =>
    probeTrace s (candidate index) ++
      if hit s (candidate index) then []
      else [event s.rip 22, event s.rip 23, event s.rip 24] ++ scanTrace s (index + 1) n

def scanHit (s : Cpu) (index : Nat) : Nat → Bool
  | 0 => false
  | n + 1 => hit s (candidate index) || scanHit s (index + 1) n

theorem result_scan (s : Cpu) : result s = if scanHit s 0 6 then 1 else 0 := by
  unfold result reference
  rw [← keys_match_table]
  rfl

private theorem shift_slot (initial : Cpu) (index : Nat) :
    rowAddress initial index + 2#64 = rowAddress initial (index + 1) := by
  unfold rowAddress
  rw [BitVec.add_assoc, show 2#64 = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_add,
    Nat.mul_add]

private theorem decrement_value (remaining : Nat) :
    BitVec.ofNat 64 (remaining + 1) - 1#64 = BitVec.ofNat 64 remaining := by
  rw [BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

private theorem advance_scan {a : Authority} {initial s : Cpu} (entry : Entry a initial) {index remaining : Nat}
    (bound : index + (remaining + 1) ≤ 6) (ready : LoopState initial s 22 index (remaining + 1)) :
    ∃ t, Replay initial.rip (continuation initial) s
      [event initial.rip 22, event initial.rip 23, event initial.rip 24] t ∧
      LoopState initial t (if remaining = 0 then 25 else 11) (index + 1) remaining := by
  obtain ⟨h22, c23⟩ := ready.cursor.arithmeticAt (j := 23) entry .add (Or.inl rfl) .r12 2 4 rfl rfl
  obtain ⟨h23, c24, zf⟩ := c23.decAt (j := 24) entry .r13 rfl rfl
  let added := arithmetic s .add .r12 2 (sitePC initial.rip 23)
  let dropped := decRegister added .r13 (sitePC initial.rip 24)
  have stored : dropped.regs.r13 = BitVec.ofNat 64 remaining := by
    change s.regs.r13 - 1#64 = _
    rw [ready.count, decrement_value]
  have moved : dropped.regs.r12 = rowAddress initial (index + 1) := by
    change s.regs.r12 + 2#64 = _
    rw [ready.row, shift_slot]
  have zeroFlag : dropped.flags.zf = (BitVec.ofNat 64 (remaining + 1) == 1#64) := by
    exact zf.trans (congrArg (· == 1#64) ready.count)
  by_cases last : remaining = 0
  · have branch : Cc.ne.eval dropped.flags = false := by
      change (!dropped.flags.zf : Bool) = false
      rw [zeroFlag, last]
      rfl
    obtain ⟨h24, c25⟩ := c24.branchAt (j := 25) entry .ne (-51#64) false rfl branch rfl
    exact ⟨_, (h22.append h23).append h24, by
      rw [if_pos last]
      exact ⟨c25, ready.key, ready.length, moved, stored, ready.stack⟩⟩
  · have diff (eq : BitVec.ofNat 64 (remaining + 1) = 1#64) : False := by
      have h := congrArg BitVec.toNat eq
      have small : remaining + 1 < 2^64 := by omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] at h
      change remaining + 1 = 1 at h
      exact last (by omega)
    have branch : Cc.ne.eval dropped.flags = true := by
      change (!dropped.flags.zf : Bool) = true
      rw [zeroFlag, beq_eq_false_iff_ne.mpr diff]
      rfl
    obtain ⟨h24, c12⟩ := c24.branchAt (j := 11) entry .ne (-51#64) true rfl branch rfl
    exact ⟨_, (h22.append h23).append h24, by
      rw [if_neg last]
      exact ⟨c12, ready.key, ready.length, moved, stored, ready.stack⟩⟩

theorem scan {auth : Authority} {initial : Cpu} (callee : CheckedCompare) (entry : Entry auth initial) :
    ∀ remaining index s, index + (remaining + 1) ≤ 6 →
    LoopState initial s 11 index (remaining + 1) →
    ∃ t, Replay initial.rip (continuation initial) s (scanTrace initial index (remaining + 1)) t ∧
      Cursor initial 26 t ∧ t.regs.rsp = spillAddress initial 7 ∧
      t.regs.rax = if scanHit initial index (remaining + 1) then 1 else 0 := by
  intro remaining
  induction remaining with
  | zero =>
    intro index s bound ready
    let i := candidate index
    have eq : i.val = index := Nat.mod_eq_of_lt (by omega)
    have ready' : LoopState initial s 11 i.val (0 + 1) := eq.symm ▸ ready
    obtain ⟨mid, first, result⟩ := probe callee entry i ready'
    cases h : hit initial i
    · simp only [h, Bool.false_eq_true, if_false, eq] at result
      obtain ⟨after, advance, next⟩ := advance_scan entry bound result
      obtain ⟨exit, cursor⟩ := next.cursor.zeroAt (j := 26) entry rfl rfl
      have path := first.append (advance.append exit)
      refine ⟨_, ?_, cursor, next.stack, ?_⟩
      · simpa only [scanTrace, ← show i = candidate index from rfl, h, Bool.false_eq_true, if_false,
          event, List.cons_append, List.nil_append, List.append_assoc] using path
      · simp only [scanHit, ← show i = candidate index from rfl, h, Bool.false_or, Bool.false_eq_true, if_false]
        rfl
    · simp only [h, if_true] at result
      refine ⟨mid, ?_, result.1, result.2.2, ?_⟩
      · simpa only [scanTrace, ← show i = candidate index from rfl, h, if_true, List.append_nil] using first
      · simpa only [scanHit, ← show i = candidate index from rfl, h, Bool.true_or, if_true] using result.2.1
  | succ n ih =>
    intro index s bound ready
    let i := candidate index
    have eq : i.val = index := Nat.mod_eq_of_lt (by omega)
    have ready' : LoopState initial s 11 i.val (n + 1 + 1) := eq.symm ▸ ready
    obtain ⟨mid, first, result⟩ := probe callee entry i ready'
    cases h : hit initial i
    · simp only [h, Bool.false_eq_true, if_false, eq] at result
      obtain ⟨after, advance, next⟩ := advance_scan entry bound result
      obtain ⟨t, rest, cursor, stack, value⟩ := ih (index + 1) after (by omega) next
      have path := first.append (advance.append rest)
      refine ⟨t, ?_, cursor, stack, ?_⟩
      · simpa only [scanTrace, ← show i = candidate index from rfl, h, Bool.false_eq_true, if_false,
          List.append_assoc] using path
      · simpa only [scanHit, ← show i = candidate index from rfl, h, Bool.false_or] using value
    · simp only [h, if_true] at result
      refine ⟨mid, ?_, result.1, result.2.2, ?_⟩
      · simpa only [scanTrace, ← show i = candidate index from rfl, h, if_true, List.append_nil] using first
      · simpa only [scanHit, ← show i = candidate index from rfl, h, Bool.true_or, if_true] using result.2.1

end Discv5.OwnedKey.X86_64
