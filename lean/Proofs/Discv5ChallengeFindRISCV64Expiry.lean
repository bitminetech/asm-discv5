import Proofs.Discv5ChallengeFindRISCV64Prepare
import Proofs.Discv5ChallengeFindRISCV64Control
import Proofs.Discv5ChallengeFindRISCV64Clear

namespace Discv5.ChallengeFind.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view word_regs)

set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1400000
set_option linter.unusedSimpArgs false

def usable (p : Placement) (s : Machine) (i : Nat) : Bool :=
  ((slotData p s i).sent != 0#64) && !(expired (clock p s) (slotData p s i))

theorem usable_not_expired {p : Placement} {s : Machine} {i : Nat} (live : usable p s i = true) :
    expired (clock p s) (slotData p s i) = false := by
  have h := (Bool.and_eq_true_iff.mp live).2
  cases ex : expired (clock p s) (slotData p s i)
  · rfl
  · simp [ex] at h

def sentEvent (p : Placement) (s : Machine) (base : Address) (site : Fin 76) (i : Nat) : Access :=
  event base site (sentAddress p s i)

def sentAfter (p : Placement) (initial s : Machine) (i : Nat) : Machine :=
  if expired (clock p initial) (slotData p initial i) then clearSent p initial s i else s

def expiryTrace (p : Placement) (s : Machine) (base : Address) (i : Nat) : List Access :=
  [sentEvent p s base 26 i, event base 27] ++
    if (slotData p s i).sent = 0#64 then []
    else [event base 28, event base 29] ++
      if expired (clock p s) (slotData p s i) then [sentEvent p s base 30 i, event base 31] else []

def loopReg (r : Register) : Bool :=
  decide (r = .x9 ∨ r = .x18 ∨ r = .x19 ∨ r = .x20 ∨ r = .x21 ∨ r = .x23)

theorem LoopState.transfer {p : Placement} {initial s t : Machine} {base : Address}
    {i j : Fin 76} {index count : Nat} (old : LoopState p initial base i s index count)
    (next : Cursor p initial base j t)
    (regs : ∀ r, loopReg r = true → t.regs.get? r = s.regs.get? r) :
    LoopState p initial base j t index count :=
  ⟨next, (regs .x9 rfl).trans old.needle, (regs .x18 rfl).trans old.endpoint,
    (regs .x20 rfl).trans old.slot, (regs .x21 rfl).trans old.count,
    (regs .x23 rfl).trans old.clock, (regs .x19 rfl).trans old.fallback⟩

theorem LoopState.branch {p : Placement} {initial s : Machine} {base : Address}
    {i j : Fin 76} {index count : Nat} (old : LoopState p initial base i s index count)
    (next : Cursor p initial base j (jumpTo s (sitePC base j))) :
    LoopState p initial base j (jumpTo s (sitePC base j)) index count := by
  apply old.transfer next
  intro r hr
  have kept := of_decide_eq_true hr
  rcases kept with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := {decide := true}) only [ jumpTo, read_put_other, Bool.false_eq_true]

theorem sentAtCurrent {p : Placement} {initial s : Machine} {base : Address} {i j : Fin 76}
    {index count : Nat} (entry : Entry p initial base) (ready : LoopState p initial base i s index count)
    (listed : index < slotCount) (op : (siteAt i).scalar = .LOAD (64, .Regidx 20, .Regidx 5, false, 8))
    (next : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    let t := writeAdvance base i s .x5 (mappedBytes (view p s) (sentAddress p initial index) 8) (sitePC base j)
    BodyReplay base (link initial) s [sentEvent p initial base i index] t ∧
      LoopState p initial base j t index count := by
  have addr : effectiveAddress s (siteAt i) = sentAddress p initial index := by
    unfold effectiveAddress
    rw [op]
    change (s.regs.get? .x20).getD 0 + 64#64 = _
    rw [ready.slot]
    rfl
  obtain ⟨run, cursor⟩ := sentAt entry ready.cursor listed .x20 .x5 ready.slot op next addr
  refine ⟨run, ready.transfer cursor ?_⟩
  intro r hr
  have kept := of_decide_eq_true hr
  rcases kept with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := {decide := true}) only [ Gpr.write, writeAdvance, prepared,
    read_put_other, Bool.false_eq_true]

private theorem clear_and_skip {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) {i count : Nat} (listed : i < slotCount)
    (ready : LoopState p initial base 30 s i count) :
    ∃ t, BodyReplay base (link initial) s [sentEvent p initial base 30 i, event base 31] t ∧
      LoopState p initial base 51 t i count ∧ t.regs.get? .x22 = s.regs.get? .x22 ∧
      t.mem = (clearSent p initial s i).mem := by
  obtain ⟨clear, c31⟩ := ready.cursor.clearAt entry listed ready.slot
  obtain ⟨jump, c51⟩ := c31.jumpAt (j := 51) entry 60 rfl rfl
  have stage := ready.transfer c31 (fun r hr => by
    have kept := of_decide_eq_true hr
    rcases kept with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (config := {decide := true}) only [clearSent, word_regs, prepared, read_put_other])
  refine ⟨_, clear.append jump, stage.branch c51, ?_, ?_⟩
  · simp (config := {decide := true}) only [jumpTo, clearSent, word_regs, prepared, read_put_other]
  · exact clearMem_congr rfl i

private theorem expiry_add {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) {i count : Nat} (ready : LoopState p initial base 28 s i count)
    (sent : s.regs.get? .x5 = some (slotData p initial i).sent) :
    ∃ t, BodyReplay base (link initial) s [event base 28] t ∧
      LoopState p initial base 29 t i count ∧
      t.regs.get? .x6 = some ((slotData p initial i).sent + timeout) ∧
      t.regs.get? .x22 = s.regs.get? .x22 ∧ t.mem = s.mem := by
  let stamp := (slotData p initial i).sent
  obtain ⟨added, at29⟩ := ready.cursor.addAt (j := 29) entry .x6 .x5 stamp 1000
    ((read_put_other _ _ _ _ (by decide)).trans sent) rfl rfl
  have stage := ready.transfer at29 (fun r hr => by
    have kept := of_decide_eq_true hr
    rcases kept with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (config := {decide := true}) only [Gpr.write, writeAdvance, prepared, read_put_other])
  refine ⟨_, added, stage, ?_, ?_, rfl⟩
  · simp (config := {decide := true}) only [Gpr.write, writeAdvance, prepared, read_put_other, read_put]
    rfl
  · simp (config := {decide := true}) only [Gpr.write, writeAdvance, prepared, read_put_other]

private theorem valid_before_deadline (now : Address) (slot : Slot) (nonzero : slot.sent ≠ 0#64) :
    decide ((now + 1#64).toNat < (slot.sent + timeout).toNat) = !expired now slot := by
  change decide ((now + 1#64).toNat < (slot.sent + timeout).toNat) =
    !(slot.sent != 0#64 && !decide ((now + 1#64).toNat < (slot.sent + timeout).toNat))
  have marked : (slot.sent != 0#64) = true := by
    rw [bne, beq_eq_false_iff_ne.mpr nonzero]
    rfl
  rw [marked]
  cases decide ((now + 1#64).toNat < (slot.sent + timeout).toNat) <;> rfl

private theorem expiry_live {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) {i count : Nat} (ready : LoopState p initial base 29 s i count)
    (ends : s.regs.get? .x6 = some ((slotData p initial i).sent + timeout))
    (decision : decide ((clock p initial + 1#64).toNat < ((slotData p initial i).sent + timeout).toNat) = true) :
    ∃ t, BodyReplay base (link initial) s [event base 29] t ∧
      LoopState p initial base 32 t i count ∧ t.regs.get? .x22 = s.regs.get? .x22 ∧ t.mem = s.mem := by
  have early : Gpr.read (prepared base 29 s) .x23 = some (clock p initial + 1#64) :=
    (read_put_other _ _ _ _ (by decide)).trans ready.clock
  have limit : Gpr.read (prepared base 29 s) .x6 = some ((slotData p initial i).sent + timeout) :=
    (read_put_other _ _ _ _ (by decide)).trans ends
  obtain ⟨branch, next⟩ := ready.cursor.orderAt (j := 32) entry .x23 .x6 _ _
    true true 10 early limit rfl decision rfl
  exact ⟨_, branch, ready.branch next,
    by simp (config := {decide := true}) only [jumpTo, read_put_other], rfl⟩

private theorem expiry_dead {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) {i count : Nat} (listed : i < slotCount) (ready : LoopState p initial base 29 s i count)
    (ends : s.regs.get? .x6 = some ((slotData p initial i).sent + timeout))
    (decision : decide ((clock p initial + 1#64).toNat < ((slotData p initial i).sent + timeout).toNat) = false) :
    ∃ t, BodyReplay base (link initial) s [event base 29, sentEvent p initial base 30 i, event base 31] t ∧
      LoopState p initial base 51 t i count ∧ t.regs.get? .x22 = s.regs.get? .x22 ∧
      t.mem = (clearSent p initial s i).mem := by
  have early : Gpr.read (prepared base 29 s) .x23 = some (clock p initial + 1#64) :=
    (read_put_other _ _ _ _ (by decide)).trans ready.clock
  have limit : Gpr.read (prepared base 29 s) .x6 = some ((slotData p initial i).sent + timeout) :=
    (read_put_other _ _ _ _ (by decide)).trans ends
  obtain ⟨branch, next⟩ := ready.cursor.orderAt (j := 30) entry .x23 .x6 _ _
    true false 10 early limit rfl decision rfl
  obtain ⟨t, tail, done, kept, memory⟩ := clear_and_skip entry listed (ready.branch next)
  exact ⟨t, branch.append tail, done, kept.trans
      (by simp (config := {decide := true}) only [jumpTo, read_put_other]),
    memory.trans (clearMem_congr rfl i)⟩

private def ExpirySteps (p : Placement) (initial s : Machine) (base : Address) (i count : Nat)
    (aged live : Bool) : Prop :=
  ∃ t, BodyReplay base (link initial) s
      ([event base 28, event base 29] ++
        if aged then [sentEvent p initial base 30 i, event base 31] else []) t ∧
    LoopState p initial base (if live then 32 else 51) t i count ∧
    t.regs.get? .x22 = s.regs.get? .x22 ∧
    t.mem = (if aged then clearSent p initial s i else s).mem

private theorem expiry_expired_steps {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) {i count : Nat} (listed : i < slotCount)
    (ready : LoopState p initial base 28 s i count)
    (value : s.regs.get? .x5 = some (slotData p initial i).sent)
    (decision : decide ((clock p initial + 1#64).toNat < ((slotData p initial i).sent + timeout).toNat) = false) :
    ExpirySteps p initial s base i count true false := by
  obtain ⟨mid, added, stage, ends, reserve, same⟩ := expiry_add entry ready value
  obtain ⟨t, branch, done, kept, memory⟩ := expiry_dead entry listed stage ends decision
  have memoryEq : t.mem = (clearSent p initial s i).mem :=
    memory.trans (clearMem_congr (p := p) (initial := initial) (a := mid) (b := s) same i)
  unfold ExpirySteps
  simp only [Bool.true_eq, Bool.false_eq_true, if_true, if_false, List.cons_append, List.nil_append]
  exact ⟨t, added.append branch, done, kept.trans reserve, memoryEq⟩

private theorem expiry_live_steps {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) {i count : Nat} (ready : LoopState p initial base 28 s i count)
    (value : s.regs.get? .x5 = some (slotData p initial i).sent)
    (decision : decide ((clock p initial + 1#64).toNat < ((slotData p initial i).sent + timeout).toNat) = true) :
    ExpirySteps p initial s base i count false true := by
  obtain ⟨mid, added, stage, ends, reserve, same⟩ := expiry_add entry ready value
  obtain ⟨t, branch, done, kept, memory⟩ := expiry_live entry stage ends decision
  unfold ExpirySteps
  simp only [Bool.true_eq, Bool.false_eq_true, if_true, if_false, List.cons_append, List.nil_append]
  exact ⟨t, added.append branch, done, kept.trans reserve, memory.trans same⟩

private theorem expiry_usable (p : Placement) (initial : Machine) (i : Nat)
    (nonzero : (slotData p initial i).sent ≠ 0#64) :
    usable p initial i = !expired (clock p initial) (slotData p initial i) := by
  have marked : ((slotData p initial i).sent != 0#64) = true := by
    rw [bne, beq_eq_false_iff_ne.mpr nonzero]
    rfl
  unfold usable
  rw [marked]
  rfl

private theorem expiry_nonzero {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) {i count : Nat} (listed : i < slotCount)
    (ready : LoopState p initial base 28 s i count)
    (value : s.regs.get? .x5 = some (slotData p initial i).sent) (nonzero : (slotData p initial i).sent ≠ 0#64) :
    ExpirySteps p initial s base i count (expired (clock p initial) (slotData p initial i)) (usable p initial i) := by
  have test := valid_before_deadline (clock p initial) (slotData p initial i) nonzero
  rw [expiry_usable p initial i nonzero]
  cases aged : expired (clock p initial) (slotData p initial i)
  · exact expiry_live_steps entry ready value (test.trans (congrArg Bool.not aged))
  · exact expiry_expired_steps entry listed ready value (test.trans (congrArg Bool.not aged))


theorem expiry {p : Placement} {initial s : Machine} {base : Address} (entry : Entry p initial base)
    {i count : Nat} (listed : i < slotCount) (ready : LoopState p initial base 26 s i count)
    (untouched : mappedBytes (view p s) (sentAddress p initial i) 8 = (slotData p initial i).sent) :
    ∃ t, BodyReplay base (link initial) s (expiryTrace p initial base i) t ∧
      LoopState p initial base (if usable p initial i then 32 else 51) t i count ∧
      t.regs.get? .x22 = s.regs.get? .x22 ∧ t.mem = (sentAfter p initial s i).mem := by
  obtain ⟨read, loop⟩ := sentAtCurrent (j := 27) entry ready listed rfl rfl
  let u := writeAdvance base 26 s .x5 (mappedBytes (view p s) (sentAddress p initial i) 8) (sitePC base 27)
  let stamp := (slotData p initial i).sent
  have word : Gpr.read (prepared base 27 u) .x5 = some stamp := by
    simp (config := {decide := true}) only [u, prepared, Gpr.read, writeAdvance, Gpr.write, read_put_other, read_put, untouched, stamp]
  by_cases free : stamp = 0#64
  · have test : ((stamp == 0#64) == true) = true := by rw [free]; rfl
    obtain ⟨branch, c51⟩ := loop.cursor.branchAt (j := 51) entry .x5 stamp true true 76 word rfl test rfl
    have dead : usable p initial i = false := by simp [usable, stamp, free]
    have time : expired (clock p initial) (slotData p initial i) = false := by simp [expired, stamp, free]
    refine ⟨jumpTo u (sitePC base 51), ?_, ?_, ?_, ?_⟩
    · rw [expiryTrace, if_pos (show (slotData p initial i).sent = 0#64 from free)]
      exact read.append branch
    · simpa only [dead, Bool.false_eq_true, if_false] using loop.branch c51
    · simp (config := {decide := true}) only [jumpTo, u, writeAdvance, Gpr.write, prepared, read_put_other]
    · unfold sentAfter
      rw [time]
      rfl
  · have test : ((stamp == 0#64) == true) = false := by rw [beq_eq_false_iff_ne.mpr free]; rfl
    obtain ⟨branch, c28⟩ := loop.cursor.branchAt (j := 28) entry .x5 stamp true false 76 word rfl test rfl
    have old : (jumpTo u (sitePC base 28)).regs.get? .x5 = some stamp := by
      simp (config := {decide := true}) only [jumpTo, u, writeAdvance, Gpr.write, prepared, read_put_other, read_put, untouched, stamp]
    obtain ⟨t, checked, done, reserve, memory⟩ := expiry_nonzero entry listed (loop.branch c28) old free
    refine ⟨t, ?_, done, ?_, memory.trans ?_⟩
    · rw [expiryTrace, if_neg (show (slotData p initial i).sent ≠ 0#64 from free)]
      exact read.append (branch.append checked)
    · exact reserve.trans (by simp (config := {decide := true}) only [jumpTo, u, writeAdvance, Gpr.write,
        prepared, read_put_other])
    · unfold sentAfter
      split <;> rfl

end Discv5.ChallengeFind.RISCV64
