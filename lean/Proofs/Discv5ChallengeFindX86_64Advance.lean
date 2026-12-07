import Proofs.Discv5ChallengeFindX86_64Expiry

namespace Discv5.ChallengeFind.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress)

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

def addressResult (s : Cpu) (result : Option Nat) : Address :=
  (result.map (slotAddress (table s))).getD 0

private theorem shift_slot (base : Address) (index : Nat) :
    slotAddress base index + 136#64 = slotAddress base (index + 1) := by
  unfold slotAddress slotSize
  rw [BitVec.add_assoc, show 136#64 = BitVec.ofNat 64 136 from rfl, ← BitVec.ofNat_add,
    Nat.add_mul]

private theorem decrement_value (remaining : Nat) :
    BitVec.ofNat 64 (remaining + 1) - 1#64 = BitVec.ofNat 64 remaining := by
  rw [BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

theorem advanceScan {a : Authority} {initial s : Cpu} (entry : Entry a initial) {index remaining : Nat}
    (bound : index + (remaining + 1) ≤ slotCount) (ready : LoopState initial s 54 index (remaining + 1)) :
    ∃ t, Replay initial.rip (continuation initial) s
      [event initial.rip 54, event initial.rip 55, event initial.rip 56] t ∧
      LoopState initial t (if remaining = 0 then 57 else 18) (index + 1) remaining ∧
      t.mem = s.mem ∧ t.regs.r14 = s.regs.r14 := by
  obtain ⟨h54, c55⟩ := ready.cursor.arithmeticAt (j := 55) entry .add (Or.inl rfl) .r12 136 7 rfl rfl
  obtain ⟨h55, c56, zf⟩ := c55.decAt (j := 56) entry .r13 rfl rfl
  let added := arithmetic s .add .r12 136 (sitePC initial.rip 55)
  let dropped := decRegister added .r13 (sitePC initial.rip 56)
  have stored : dropped.regs.r13 = BitVec.ofNat 64 remaining := by
    change s.regs.r13 - 1#64 = _
    rw [ready.count, decrement_value]
  have moved : dropped.regs.r12 = slotAddress (table initial) (index + 1) := by
    change s.regs.r12 + 136#64 = _
    rw [ready.slot, shift_slot]
  have zeroFlag : dropped.flags.zf = (BitVec.ofNat 64 (remaining + 1) == 1#64) := by
    exact zf.trans (congrArg (· == 1#64) ready.count)
  by_cases last : remaining = 0
  · have branch : Cc.ne.eval dropped.flags = false := by
      change (!dropped.flags.zf : Bool) = false
      rw [zeroFlag, last]
      rfl
    obtain ⟨h56, c57⟩ := c56.branchLengthAt (j := 57) entry .ne (-140#64) false 6 rfl branch rfl
    refine ⟨_, (h54.append h55).append h56, ?_, rfl, rfl⟩
    rw [if_pos last]
    exact ⟨c57, ready.needle, ready.endpoint, moved, stored, ready.stack, ready.clock, ready.fallback⟩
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
    obtain ⟨h56, c18⟩ := c56.branchLengthAt (j := 18) entry .ne (-140#64) true 6 rfl branch rfl
    refine ⟨_, (h54.append h55).append h56, ?_, rfl, rfl⟩
    rw [if_neg last]
    exact ⟨c18, ready.needle, ready.endpoint, moved, stored, ready.stack, ready.clock, ready.fallback⟩

abbrev Spare := Option (Nat × Address)

def spareAddress (s : Cpu) (spare : Spare) : Address := addressResult s (spare.map Prod.fst)

def choiceTrace (s : Cpu) : List Access :=
  [event s.rip 57, readEvent s.rip 58 (spillAddress s 9) 8, event s.rip 59] ++
    if any s = 0#64 then [] else [event s.rip 60]

private theorem prepare_choice {a : Authority} {initial s : Cpu} (entry : Entry a initial)
    (ready : Cursor initial 57 s) (sp : s.regs.rsp = spillAddress initial 9)
    (fallback : s.mem.readSize .q (spillAddress initial 9) = any initial) :
    ∃ t, Replay initial.rip (continuation initial) s
        [event initial.rip 57, readEvent initial.rip 58 (spillAddress initial 9) 8] t ∧
      Cursor initial 59 t ∧ t.regs.rsp = s.regs.rsp ∧ t.regs.r14 = s.regs.r14 ∧
      t.regs.rax = 0#64 ∧ t.mem = s.mem ∧ Cc.e.eval t.flags = (any initial == 0#64) := by
  obtain ⟨zero, c58⟩ := ready.zeroAt (j := 58) entry .rax 2 rfl rfl
  let u := zeroRegister s .rax (sitePC initial.rip 58)
  obtain ⟨test, c59, zf⟩ := c58.cmpAt (j := 59) entry .rsp 0 5 rfl rfl
  let v := cmpWord u (u.regs.get .rsp + 0#64) (sitePC initial.rip 59)
  have address : u.regs.get .rsp + 0#64 = spillAddress initial 9 := by
    change s.regs.rsp + 0#64 = _
    rw [sp, BitVec.add_zero]
  have memoryRead : Replay initial.rip (continuation initial) u
      [readEvent initial.rip 58 (spillAddress initial 9) 8] v :=
    congrArg (fun p => [readEvent initial.rip 58 p 8]) address ▸ test
  refine ⟨v, zero.append memoryRead, c59, rfl, rfl, rfl, rfl, ?_⟩
  apply zf.trans
  change (s.mem.readSize .q (u.regs.get .rsp + 0#64) == 0#64) = _
  rw [address]
  exact congrArg (· == 0#64) fallback

theorem pick_spare {a : Authority} {initial s : Cpu} (entry : Entry a initial) {index : Nat}
    (ready : LoopState initial s 57 index 0) (spare : Spare) (known : s.regs.r14 = spareAddress initial spare) :
    ∃ t, Replay initial.rip (continuation initial) s (choiceTrace initial) t ∧ Cursor initial 61 t ∧
      t.regs.rsp = spillAddress initial 9 ∧ t.mem = s.mem ∧
      t.regs.rax = addressResult initial (if any initial = 0#64 then none else spare.map Prod.fst) := by
  obtain ⟨v, prefixRun, c59, sp, reg, zero, mem, cond⟩ := prepare_choice entry ready.cursor ready.stack ready.fallback
  by_cases free : any initial = 0#64
  · obtain ⟨jump, c61⟩ := c59.branchAt (j := 61) entry .e 3 true rfl (cond.trans (by rw [free]; rfl)) rfl
    refine ⟨v.setRip (sitePC initial.rip 61), ?_, c61, sp.trans ready.stack, mem, ?_⟩
    · simpa [choiceTrace, free] using prefixRun.append jump
    · rw [if_pos free]
      exact zero
  · obtain ⟨jump, c60⟩ := c59.branchAt (j := 60) entry .e 3 false rfl
      (cond.trans (beq_eq_false_iff_ne.mpr free)) rfl
    obtain ⟨move, c61⟩ := c60.moveAt (j := 61) entry .rax .r14 3 rfl rfl
    refine ⟨_, ?_, c61, sp.trans ready.stack, mem, ?_⟩
    · simpa [choiceTrace, free] using prefixRun.append (jump.append move)
    · rw [if_neg free]
      exact reg.trans known

end Discv5.ChallengeFind.X86_64
