import Proofs.Discv5ChallengeFindRISCV64Advance

namespace Discv5.ChallengeFind.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)

set_option Elab.async false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

abbrev Spare := Option (Nat × Address)

def spareAddress (p : Placement) (initial : Machine) (spare : Spare) : Address :=
  (spare.map (fun pair => slotAddress (table p initial) pair.1)).getD 0

structure SpareOK (p : Placement) (initial s : Machine) (index : Nat) (spare : Spare) : Prop where
  reg : s.regs.get? .x22 = some (spareAddress p initial spare)
  before : ∀ pair, spare = some pair → pair.1 < index
  sent : ∀ pair, spare = some pair →
    mappedBytes (view p s) (sentAddress p initial pair.1) 8 = pair.2

theorem SpareOK.transport {p : Placement} {initial s t : Machine} {index : Nat} {spare : Spare}
    (valid : SpareOK p initial s index spare) (reg : t.regs.get? .x22 = s.regs.get? .x22)
    (sent : ∀ j < index, mappedBytes (view p t) (sentAddress p initial j) 8 =
      mappedBytes (view p s) (sentAddress p initial j) 8) :
    SpareOK p initial t index spare :=
  ⟨reg.trans valid.reg, valid.before, fun pair eq => (sent _ (valid.before pair eq)).trans (valid.sent pair eq)⟩

theorem SpareOK.step {p : Placement} {initial s : Machine} {index : Nat} {spare : Spare}
    (valid : SpareOK p initial s index spare) : SpareOK p initial s (index + 1) spare :=
  ⟨valid.reg, fun _ eq => Nat.lt_succ_of_lt (valid.before _ eq), valid.sent⟩

theorem spareMove {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) {i n : Nat} {k l : Fin 76}
    (ready : LoopState p initial base k s i n) (sent : Address)
    (marker : mappedBytes (view p s) (sentAddress p initial i) 8 = sent)
    (op : (siteAt k).scalar = .RTYPE (.Regidx 20, .Regidx 0, .Regidx 22, .ADD))
    (next : (siteAt k).offset + (siteAt k).encoding.width = (siteAt l).offset) :
    ∃ t, BodyReplay base (link initial) s [event base k] t ∧
      LoopState p initial base l t i n ∧ t.mem = s.mem ∧ SpareOK p initial t (i+1) (some (i,sent)) := by
  let address := slotAddress (table p initial) i
  have read : Gpr.read (prepared base k s) .x20 = some address :=
    (read_put_other _ _ _ _ (by decide)).trans ready.slot
  obtain ⟨run, ok⟩ := ready.cursor.moveAt entry .x22 .x20 address read op next
  refine ⟨_, run, ready.transfer ok ?_, rfl, ?_⟩
  · intro reg h
    have kept := of_decide_eq_true h
    rcases kept with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (config := {decide := true}) only [ writeAdvance, Gpr.write,
      prepared, read_put_other, Bool.false_eq_true]
  · refine ⟨?_, fun _ eq => Option.some.inj eq ▸ Nat.lt_succ_self i, fun _ eq => Option.some.inj eq ▸ marker⟩
    exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)

theorem readSpare {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) {i n j : Nat} {k l : Fin 76} {old : Address}
    (listed : i < slotCount) (ready : LoopState p initial base k s i n)
    (spare : SpareOK p initial s i (some (j,old)))
    (op : (siteAt k).scalar = .LOAD (64, .Regidx 22, .Regidx 6, false, 8))
    (next : (siteAt k).offset + (siteAt k).encoding.width = (siteAt l).offset) :
    let t := writeAdvance base k s .x6 old (sitePC base l)
    BodyReplay base (link initial) s [sentEvent p initial base k j] t ∧
      LoopState p initial base l t i n ∧ SpareOK p initial t i (some (j,old)) := by
  have source : Gpr.read s .x22 = some (slotAddress (table p initial) j) := spare.reg
  have address : effectiveAddress s (siteAt k) = sentAddress p initial j := by
    unfold effectiveAddress
    rw [op]
    change (s.regs.get? .x22).getD 0 + 64#64 = _
    rw [show s.regs.get? .x22 = _ from source]
    rfl
  have step := sentAt entry ready.cursor (show j < slotCount from Nat.lt_trans (spare.before (j,old) rfl) listed)
    .x22 .x6 source op next address
  dsimp only at step
  rw [spare.sent (j,old) rfl] at step
  refine ⟨step.1, ready.transfer step.2 ?_, spare.transport ?_ (fun _ _ => rfl)⟩
  · intro reg h
    have kept := of_decide_eq_true h
    rcases kept with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (config := {decide := true}) only [ writeAdvance, Gpr.write,
      prepared, read_put_other, Bool.false_eq_true]
  · simp (config := {decide := true}) only [writeAdvance, Gpr.write, prepared, read_put_other]

theorem SpareOK.branch {p : Placement} {initial s : Machine} {index : Nat} {spare : Spare} (pc : Address)
    (ok : SpareOK p initial s index spare) : SpareOK p initial (jumpTo s pc) index spare :=
  ok.transport (by simp (config := {decide := true}) only [jumpTo, read_put_other]) (fun _ _ => rfl)

def freeTrace (p : Placement) (initial : Machine) (base : Address) (spare : Spare) : List Access :=
  [event base 51] ++ match spare with
    | none => [event base 54]
    | some (j, old) => [sentEvent p initial base 52 j, event base 53] ++
        if old = 0#64 then [] else [event base 54]

private theorem spare_empty {p : Placement} {initial s : Machine} {base : Address} {i : Nat} {spare : Spare}
    (entry : Entry p initial base) (listed : i < slotCount)
    (ok : SpareOK p initial s i spare) :
    ((spareAddress p initial spare == 0#64) == true) = spare.isNone := by
  cases spare with
  | none => rfl
  | some pair =>
    have bound := ok.before pair rfl
    have nz := slot_nonzero entry (Nat.lt_trans bound listed)
    change ((slotAddress (table p initial) pair.1 == 0#64) == true) = false
    rw [beq_eq_false_iff_ne.mpr nz]
    rfl

theorem remember_free {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) {i n : Nat} (listed : i < slotCount)
    (ready : LoopState p initial base 51 s i n) (spare : Spare) (ok : SpareOK p initial s i spare)
    (empty : mappedBytes (view p s) (sentAddress p initial i) 8 = 0#64) :
    ∃ t, BodyReplay base (link initial) s (freeTrace p initial base spare) t ∧
      LoopState p initial base 55 t i n ∧ t.mem = s.mem ∧
      SpareOK p initial t (i+1) (remember spare i 0#64) := by
  have arg : Gpr.read (prepared base 51 s) .x22 = some (spareAddress p initial spare) :=
    (read_put_other _ _ _ _ (by decide)).trans ok.reg
  have test := spare_empty entry listed ok
  cases spare with
  | none =>
    obtain ⟨first, c54⟩ := ready.cursor.branchAt (j := 54) entry .x22 _ true true 12 arg rfl test rfl
    obtain ⟨t, move, done, mem, picked⟩ := spareMove (l := 55) entry (ready.branch c54) 0 empty rfl rfl
    exact ⟨t, first.append move, done, mem, picked⟩
  | some pair =>
    obtain ⟨j, old⟩ := pair
    obtain ⟨first, c52⟩ := ready.cursor.branchAt (j := 52) entry .x22 _ true false 12 arg rfl test rfl
    obtain ⟨ld, seen, so⟩ := readSpare (l := 53) entry listed (ready.branch c52) (ok.branch _) rfl rfl
    let u := writeAdvance base 52 (jumpTo s (sitePC base 52)) .x6 old (sitePC base 53)
    have value : Gpr.read (prepared base 53 u) .x6 = some old := by
      simp (config := {decide := true}) only [u, Gpr.read, writeAdvance, Gpr.write, prepared, read_put_other, read_put]
    by_cases free : old = 0#64
    · have test : ((old == 0#64) == true) = true := by rw [free]; rfl
      obtain ⟨next, c55⟩ := seen.cursor.branchAt (j := 55) entry .x6 _ true true 6 value rfl test rfl
      refine ⟨_, ?_, seen.branch c55, rfl, ?_⟩
      · simpa [freeTrace, free, List.append_assoc] using first.append (ld.append next)
      · simpa [remember, free] using (so.branch (sitePC base 55)).step
    · have test : ((old == 0#64) == true) = false := by rw [beq_eq_false_iff_ne.mpr free]; rfl
      obtain ⟨next, c54⟩ := seen.cursor.branchAt (j := 54) entry .x6 _ true false 6 value rfl test rfl
      obtain ⟨t, move, done, mem, picked⟩ := spareMove (l := 55) entry (seen.branch c54) 0 empty rfl rfl
      have positive : (0#64) < old := Nat.pos_of_ne_zero (fun h => free (BitVec.eq_of_toNat_eq h))
      exact ⟨t, by simpa [freeTrace, free, List.append_assoc] using first.append (ld.append (next.append move)),
        done, mem, by simpa [remember, positive] using picked⟩

def occupiedTrace (p : Placement) (initial : Machine) (base : Address) (i : Nat) (spare : Spare) : List Access :=
  [event base 44] ++ match spare with
  | none => [event base 49, event base 50]
  | some (j, old) => [sentEvent p initial base 45 j, event base 46] ++
      if old = 0#64 then []
      else [sentEvent p initial base 47 i, event base 48] ++
        if (slotData p initial i).sent < old then [event base 49, event base 50] else []

private theorem chooseSpare {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) {i n : Nat}
    (ready : LoopState p initial base 49 s i n)
    (current : mappedBytes (view p s) (sentAddress p initial i) 8 = (slotData p initial i).sent) :
    ∃ t, BodyReplay base (link initial) s [event base 49, event base 50] t ∧
      LoopState p initial base 55 t i n ∧ t.mem = s.mem ∧
      SpareOK p initial t (i+1) (some (i,(slotData p initial i).sent)) := by
  obtain ⟨u, mv, next, mem, spare⟩ := spareMove (l := 50) entry ready _ current rfl rfl
  obtain ⟨jump, done⟩ := next.cursor.jumpAt (j := 55) entry 16 rfl rfl
  exact ⟨_, mv.append jump, next.branch done, mem, spare.branch _⟩

private theorem compareOlder {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) {i n j : Nat} {old : Address} (listed : i < slotCount)
    (ready : LoopState p initial base 47 s i n) (spare : SpareOK p initial s i (some (j, old)))
    (reg : s.regs.get? .x6 = some old)
    (current : mappedBytes (view p s) (sentAddress p initial i) 8 = (slotData p initial i).sent) :
    ∃ t, BodyReplay base (link initial) s
      ([sentEvent p initial base 47 i, event base 48] ++
        if (slotData p initial i).sent < old then [event base 49, event base 50] else []) t ∧
      LoopState p initial base 55 t i n ∧ t.mem = s.mem ∧
      SpareOK p initial t (i+1) (remember (some (j,old)) i (slotData p initial i).sent) := by
  obtain ⟨loaded, seen⟩ := sentAtCurrent (j := 48) entry ready listed rfl rfl
  let u := writeAdvance base 47 s .x5 (mappedBytes (view p s) (sentAddress p initial i) 8) (sitePC base 48)
  let stamp := (slotData p initial i).sent
  have r5 : Gpr.read (prepared base 48 u) .x5 = some stamp := by
    simp (config := {decide := true}) only [u, Gpr.read, writeAdvance, Gpr.write, prepared, read_put_other, read_put, current, stamp]
  have r6 : Gpr.read (prepared base 48 u) .x6 = some old := by
    simpa (config := {decide := true}) only [u, Gpr.read, writeAdvance, Gpr.write, prepared, read_put_other] using reg
  have so : SpareOK p initial u i (some (j,old)) := spare.transport
    (by simp (config := {decide := true}) only [u, writeAdvance, Gpr.write, prepared, read_put_other]) (fun _ _ => rfl)
  by_cases newer : stamp < old
  · have test : decide (old.toNat ≤ stamp.toNat) = false := decide_eq_false (by exact Nat.not_le_of_gt newer)
    obtain ⟨b, c49⟩ := seen.cursor.orderAt (j := 49) entry .x5 .x6 stamp old false false 22 r5 r6 rfl test rfl
    obtain ⟨t, choose, done, mem, placed⟩ := chooseSpare entry (seen.branch c49) current
    exact ⟨t, by simpa [stamp, newer, List.append_assoc] using loaded.append (b.append choose),
      done, mem, by simpa [remember, stamp, newer] using placed⟩
  · have test : decide (old.toNat ≤ stamp.toNat) = true := decide_eq_true (Nat.le_of_not_lt newer)
    obtain ⟨b, c55⟩ := seen.cursor.orderAt (j := 55) entry .x5 .x6 stamp old false true 22 r5 r6 rfl test rfl
    exact ⟨_, by simpa [stamp, newer] using loaded.append b, seen.branch c55, rfl,
      by simpa [remember, stamp, newer] using (so.branch (sitePC base 55)).step⟩

theorem remember_occupied {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) {i n : Nat} (listed : i < slotCount)
    (ready : LoopState p initial base 44 s i n) (spare : Spare) (ok : SpareOK p initial s i spare)
    (_live : (slotData p initial i).sent ≠ 0#64)
    (current : mappedBytes (view p s) (sentAddress p initial i) 8 = (slotData p initial i).sent) :
    ∃ t, BodyReplay base (link initial) s (occupiedTrace p initial base i spare) t ∧
      LoopState p initial base 55 t i n ∧ t.mem = s.mem ∧
      SpareOK p initial t (i+1) (remember spare i (slotData p initial i).sent) := by
  have arg : Gpr.read (prepared base 44 s) .x22 = some (spareAddress p initial spare) :=
    (read_put_other _ _ _ _ (by decide)).trans ok.reg
  have test := spare_empty entry listed ok
  cases spare with
  | none =>
    obtain ⟨first, c49⟩ := ready.cursor.branchAt (j := 49) entry .x22 _ true true 20 arg rfl test rfl
    obtain ⟨t, choose, done, mem, picked⟩ := chooseSpare entry (ready.branch c49) current
    exact ⟨t, first.append choose, done, mem, picked⟩
  | some pair =>
    obtain ⟨j, old⟩ := pair
    obtain ⟨first, c45⟩ := ready.cursor.branchAt (j := 45) entry .x22 _ true false 20 arg rfl test rfl
    obtain ⟨ld, seen, so⟩ := readSpare (l := 46) entry listed (ready.branch c45) (ok.branch _) rfl rfl
    let u := writeAdvance base 45 (jumpTo s (sitePC base 45)) .x6 old (sitePC base 46)
    have value : Gpr.read (prepared base 46 u) .x6 = some old := by
      simp (config := {decide := true}) only [u, Gpr.read, writeAdvance, Gpr.write, prepared, read_put_other, read_put]
    by_cases empty : old = 0#64
    · have test : ((old == 0#64) == true) = true := by rw [empty]; rfl
      obtain ⟨next, c55⟩ := seen.cursor.branchAt (j := 55) entry .x6 _ true true 30 value rfl test rfl
      refine ⟨_, ?_, seen.branch c55, rfl, ?_⟩
      · simpa [occupiedTrace, empty, List.append_assoc] using first.append (ld.append next)
      · simpa [remember, empty] using (so.branch (sitePC base 55)).step
    · have test : ((old == 0#64) == true) = false := by rw [beq_eq_false_iff_ne.mpr empty]; rfl
      obtain ⟨next, c47⟩ := seen.cursor.branchAt (j := 47) entry .x6 _ true false 30 value rfl test rfl
      have reg : (jumpTo u (sitePC base 47)).regs.get? .x6 = some old := by
        simpa (config := {decide := true}) only [jumpTo, Gpr.read, prepared, read_put_other] using value
      obtain ⟨t, compared, done, mem, picked⟩ := compareOlder entry listed (seen.branch c47) (so.branch _) reg current
      exact ⟨t, by simpa [occupiedTrace, empty, List.append_assoc] using first.append (ld.append (next.append compared)),
        done, mem, picked⟩

def addressResult (p : Placement) (initial : Machine) (result : Option Nat) : Address :=
  (result.map (slotAddress (table p initial))).getD 0

def choiceTrace (s : Machine) (base : Address) : List Access :=
  [event base 58, event base 59] ++ if any s = 0#64 then [] else [event base 60]

theorem pick_spare {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) {i : Nat} (ready : LoopState p initial base 58 s i 0)
    (spare : Spare) (reg : s.regs.get? .x22 = some (spareAddress p initial spare)) :
    ∃ t, BodyReplay base (link initial) s (choiceTrace initial base) t ∧
      Cursor p initial base 61 t ∧ t.mem = s.mem ∧
      t.regs.get? .x10 = some (addressResult p initial (if any initial = 0#64 then none else spare.map Prod.fst)) := by
  obtain ⟨init, c59⟩ := ready.cursor.addAt (j := 59) entry .x10 .zero 0 0 rfl rfl rfl
  let u := writeAdvance base 58 s .x10 0 (sitePC base 59)
  have flag : Gpr.read (prepared base 59 u) .x19 = some (any initial) := by
    simpa (config := {decide := true}) only [Gpr.read, u, writeAdvance, Gpr.write, prepared, read_put_other] using ready.fallback
  by_cases off : any initial = 0#64
  · have test : ((any initial == 0#64) == true) = true := by rw [off]; rfl
    obtain ⟨branch, done⟩ := c59.branchAt (j := 61) entry .x19 _ true true 6 flag rfl test rfl
    refine ⟨_, by simpa [choiceTrace, off] using init.append branch, done, rfl, ?_⟩
    simp (config := {decide := true}) only [jumpTo, writeAdvance, Gpr.write, prepared, read_put_other, read_put, off, if_true]
    rfl
  · have test : ((any initial == 0#64) == true) = false := by rw [beq_eq_false_iff_ne.mpr off]; rfl
    obtain ⟨branch, c60⟩ := c59.branchAt (j := 60) entry .x19 _ true false 6 flag rfl test rfl
    have arg : Gpr.read (prepared base 60 (jumpTo u (sitePC base 60))) .x22 = some (spareAddress p initial spare) := by
      simpa (config := {decide := true}) only [u, Gpr.read, jumpTo, writeAdvance, Gpr.write, prepared, read_put_other] using reg
    obtain ⟨last, done⟩ := c60.moveAt (j := 61) entry .x10 .x22 _ arg rfl rfl
    refine ⟨_, by simpa only [choiceTrace, if_neg off] using init.append (branch.append last), done, rfl, ?_⟩
    simp (config := {decide := true}) only [jumpTo, writeAdvance, Gpr.write, prepared, read_put_other, read_put, if_neg off]
    change some (spareAddress p initial spare) = some (addressResult p initial (spare.map Prod.fst))
    cases spare <;> rfl

end Discv5.ChallengeFind.RISCV64
