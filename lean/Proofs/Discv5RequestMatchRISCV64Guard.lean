import Proofs.Discv5RequestMatchRISCV64Prepare
import Proofs.Discv5RequestMatchRISCV64Control

namespace Discv5.RequestMatch.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1100000
set_option linter.unusedSimpArgs false

def fieldEvent (p : Placement) (s : Machine) (base : Address) (site : Fin 60) (index : Nat)
    (offset : Address) : Access := event base site (slotAddress (table p s) index + offset)

def active (p : Placement) (s : Machine) (index : Nat) : Bool := (slotData p s index).marker != 0#8
def kindMatches (p : Placement) (s : Machine) (index : Nat) : Bool :=
  (slotData p s index).kind.zeroExtend 64 == (query p s).kind
def idWordMatches (p : Placement) (s : Machine) (index : Nat) : Bool :=
  (slotData p s index).requestId == (query p s).requestId

def eligible (p : Placement) (s : Machine) (index : Nat) : Bool :=
  active p s index && kindMatches p s index && idWordMatches p s index

def guardTrace (p : Placement) (s : Machine) (base : Address) (index : Nat) : List Access :=
  fieldEvent p s base 23 index 124 :: event base 24 ::
  (if active p s index then
    [fieldEvent p s base 25 index 125, event base 26] ++
    if kindMatches p s index then [fieldEvent p s base 27 index 104, event base 28] else []
  else [])

theorem LoopState.transfer {p : Placement} {initial s t : Machine} {base : Address}
    {i j : Fin 60} {index count : Nat} (ready : LoopState p initial base i s index count)
    (cursor : Cursor p initial base j t)
    (same : ∀ r : Register, r = .x9 ∨ r = .x18 ∨ r = .x19 ∨ r = .x20 ∨ r = .x21 ∨ r = .x26 →
      t.regs.get? r = s.regs.get? r) : LoopState p initial base j t index count := by
  exact ⟨cursor, (same .x9 (.inl rfl)).trans ready.needle,
    (same .x18 (.inr (.inl rfl))).trans ready.requestId,
    (same .x19 (.inr (.inr (.inl rfl)))).trans ready.kind,
    (same .x26 (.inr (.inr (.inr (.inr (.inr rfl)))))).trans ready.scratch,
    (same .x20 (.inr (.inr (.inr (.inl rfl))))).trans ready.slot,
    (same .x21 (.inr (.inr (.inr (.inr (.inl rfl)))))).trans ready.count⟩

theorem LoopState.transferJump {p : Placement} {initial s : Machine} {base : Address}
    {i j : Fin 60} {index count : Nat} (ready : LoopState p initial base i s index count)
    (cursor : Cursor p initial base j (jumpTo s (sitePC base j))) :
    LoopState p initial base j (jumpTo s (sitePC base j)) index count := by
  apply ready.transfer cursor
  intro r one
  rcases one with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := {decide := true}) only [jumpTo, read_put_other]

theorem LoopState.transferScratch {p : Placement} {initial s : Machine} {base : Address}
    {i j : Fin 60} {index count : Nat} (ready : LoopState p initial base i s index count)
    (dest : Gpr) (value : Address) (temporary : dest = .x5 ∨ dest = .x10 ∨ dest = .x11 ∨ dest = .x12)
    (cursor : Cursor p initial base j (writeAdvance base i s dest value (sitePC base j))) :
    LoopState p initial base j (writeAdvance base i s dest value (sitePC base j)) index count := by
  apply ready.transfer cursor
  intro r one
  rcases temporary with rfl | rfl | rfl | rfl <;>
    rcases one with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp (config := {decide := true}) only [writeAdvance, prepared, Gpr.write, read_put_other]

private theorem request_guard {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) {index count : Nat} (listed : index < slotCount)
    (ready : LoopState p initial base 27 s index count) :
    ∃ t, Replay base (link initial) s [fieldEvent p initial base 27 index 104, event base 28] t ∧
      LoopState p initial base (if idWordMatches p initial index then 29 else 41) t index count := by
  let v := (slotData p initial index).requestId
  let u := writeAdvance base 27 s .x5 v (sitePC base 28)
  obtain ⟨h27, c28⟩ := request_wordAt entry ready.cursor listed ready.slot
  have saved := ready.transferScratch .x5 v (.inl rfl) c28
  have left : Gpr.read (prepared base 28 u) .x5 = some v := by
    simp (config := {decide := true}) only [Gpr.read, u, prepared, writeAdvance, Gpr.write, read_put_other, read_put]
  have right : Gpr.read (prepared base 28 u) .x18 = some (query p initial).requestId :=
    (read_put_other _ _ _ _ (by decide)).trans saved.requestId
  cases same : idWordMatches p initial index
  · have test : ((v == (query p initial).requestId) == false) = true := congrArg (· == false) same
    obtain ⟨h28, c41⟩ := c28.branchAt (j := 41) entry .x5 .x18 v _ false true 40 left right rfl test rfl
    exact ⟨_, (h27.append h28).raw, saved.transferJump c41⟩
  · have test : ((v == (query p initial).requestId) == false) = false := congrArg (· == false) same
    obtain ⟨h28, c29⟩ := c28.branchAt (j := 29) entry .x5 .x18 v _ false false 40 left right rfl test rfl
    exact ⟨_, (h27.append h28).raw, saved.transferJump c29⟩

private theorem kind_guard {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) {index count : Nat} (listed : index < slotCount)
    (ready : LoopState p initial base 25 s index count) :
    ∃ t, Replay base (link initial) s ([fieldEvent p initial base 25 index 125, event base 26] ++
      if kindMatches p initial index then [fieldEvent p initial base 27 index 104, event base 28] else []) t ∧
      LoopState p initial base (if kindMatches p initial index && idWordMatches p initial index then 29 else 41) t index count := by
  let v := (slotData p initial index).kind.zeroExtend 64
  let u := writeAdvance base 25 s .x5 v (sitePC base 26)
  obtain ⟨h25, c26⟩ := slot_byteAt (j := 26) entry ready.cursor (off := 125) listed (by decide) ready.slot rfl rfl rfl
  have saved := ready.transferScratch .x5 v (.inl rfl) c26
  have left : Gpr.read (prepared base 26 u) .x5 = some v := by
    simp (config := {decide := true}) only [Gpr.read, u, prepared, writeAdvance, Gpr.write, read_put_other, read_put]
  have right : Gpr.read (prepared base 26 u) .x19 = some (query p initial).kind :=
    (read_put_other _ _ _ _ (by decide)).trans saved.kind
  cases same : kindMatches p initial index
  · have test : ((v == (query p initial).kind) == false) = true := congrArg (· == false) same
    obtain ⟨h26, c41⟩ := c26.branchAt (j := 41) entry .x5 .x19 v _ false true 48 left right rfl test rfl
    refine ⟨jumpTo u (sitePC base 41), ?_, saved.transferJump c41⟩
    simpa only [Bool.false_eq_true, if_false, List.append_nil] using (h25.append h26).raw
  · have test : ((v == (query p initial).kind) == false) = false := congrArg (· == false) same
    obtain ⟨h26, c27⟩ := c26.branchAt (j := 27) entry .x5 .x19 v _ false false 48 left right rfl test rfl
    obtain ⟨t, rid, checked⟩ := request_guard entry listed (saved.transferJump c27)
    exact ⟨t, (h25.append h26).raw.append rid, checked⟩

private theorem marker_equal (b : BitVec 8) (empty : b = 0#8) :
    ((b.zeroExtend 64 == 0#64) == true) = true := by
  subst b
  rfl

private theorem marker_active (b : BitVec 8) (filled : b ≠ 0#8) :
    (b != 0#8) = true := by
  change (!(b == 0#8)) = true
  rw [beq_eq_false_iff_ne.mpr filled]
  rfl

private theorem marker_unequal (b : BitVec 8) (filled : b ≠ 0#8) :
    ((b.zeroExtend 64 == 0#64) == true) = false := by
  have neg : (b.zeroExtend 64 == 0#64) = false := by
    apply beq_eq_false_iff_ne.mpr
    intro eq
    apply filled
    have narrowed := congrArg (BitVec.setWidth 8) eq
    change (b.setWidth 64).setWidth 8 = (0#64).setWidth 8 at narrowed
    rwa [BitVec.setWidth_setWidth (by decide : ¬ (64 < 8 ∧ 64 < 8)), BitVec.setWidth_eq, BitVec.setWidth_zero] at narrowed
  exact congrArg (· == true) neg

private theorem marker_inactive (b : BitVec 8) (empty : b = 0#8) :
    (b != 0#8) = false := by
  subst b
  rfl

private theorem after_empty {p : Placement} {initial u : Machine} {base : Address} {index count : Nat}
    (entry : Entry p initial base) (ready : LoopState p initial base 24 u index count)
    (marker : BitVec 8) (free : marker = 0#8)
    (known : Gpr.read (prepared base 24 u) .x5 = some (marker.zeroExtend 64)) :
    ∃ t, Replay base (link initial) u [event base 24] t ∧ LoopState p initial base 41 t index count := by
  obtain ⟨branch, cursor⟩ := ready.cursor.branchAt (j := 41) entry .x5 .zero (marker.zeroExtend 64) 0
    true true 56 known rfl rfl (marker_equal marker free) rfl
  exact ⟨_, branch.raw, ready.transferJump cursor⟩

private theorem after_occupied {p : Placement} {initial u : Machine} {base : Address} {index count : Nat}
    (entry : Entry p initial base) (listed : index < slotCount) (ready : LoopState p initial base 24 u index count)
    (marker : BitVec 8) (filled : marker ≠ 0#8)
    (known : Gpr.read (prepared base 24 u) .x5 = some (marker.zeroExtend 64)) :
    ∃ t, Replay base (link initial) u
      ([event base 24, fieldEvent p initial base 25 index 125, event base 26] ++
        if kindMatches p initial index then [fieldEvent p initial base 27 index 104, event base 28] else []) t ∧
      LoopState p initial base (if kindMatches p initial index && idWordMatches p initial index then 29 else 41) t index count := by
  obtain ⟨branch, cursor⟩ := ready.cursor.branchAt (j := 25) entry .x5 .zero (marker.zeroExtend 64) 0
    true false 56 known rfl rfl (marker_unequal marker filled) rfl
  obtain ⟨t, rest, checked⟩ := kind_guard entry listed (ready.transferJump cursor)
  exact ⟨t, branch.raw.append rest, checked⟩

private theorem setup_marker {p : Placement} {initial s : Machine} {base : Address} {index count : Nat}
    (entry : Entry p initial base) (listed : index < slotCount) (ready : LoopState p initial base 23 s index count) :
    ∃ u, BodyReplay base (link initial) s [fieldEvent p initial base 23 index 124] u ∧
      LoopState p initial base 24 u index count ∧
      Gpr.read (prepared base 24 u) .x5 = some ((slotData p initial index).marker.zeroExtend 64) := by
  let v := (slotData p initial index).marker.zeroExtend 64
  let u := writeAdvance base 23 s .x5 v (sitePC base 24)
  obtain ⟨h23, c24⟩ := slot_byteAt (j := 24) entry ready.cursor (off := 124) listed (by decide) ready.slot rfl rfl rfl
  refine ⟨u, h23, ready.transferScratch .x5 v (.inl rfl) c24, ?_⟩
  simp (config := {decide := true}) only [Gpr.read, u, prepared, writeAdvance, Gpr.write, read_put_other, read_put]
  rfl

private theorem finish_empty {p : Placement} {initial s u t : Machine} {base : Address} {index count : Nat}
    (inactive : active p initial index = false)
    (load : BodyReplay base (link initial) s [fieldEvent p initial base 23 index 124] u)
    (branch : Replay base (link initial) u [event base 24] t)
    (checked : LoopState p initial base 41 t index count) :
    Replay base (link initial) s (guardTrace p initial base index) t ∧
      LoopState p initial base (if eligible p initial index then 29 else 41) t index count := by
  have events : guardTrace p initial base index = [fieldEvent p initial base 23 index 124, event base 24] := by
    exact congrArg (fun tail => fieldEvent p initial base 23 index 124 :: event base 24 :: tail)
      (if_neg (fun h => Bool.noConfusion (inactive.symm.trans h)))
  have destination : (if eligible p initial index then (29 : Fin 60) else 41) = 41 := by
    unfold eligible
    rw [inactive]
    rfl
  exact ⟨events.symm ▸ load.raw.append branch, destination.symm ▸ checked⟩

private theorem finish_occupied {p : Placement} {initial s u t : Machine} {base : Address} {index count : Nat}
    (occupied : active p initial index = true)
    (load : BodyReplay base (link initial) s [fieldEvent p initial base 23 index 124] u)
    (rest : Replay base (link initial) u
      ([event base 24, fieldEvent p initial base 25 index 125, event base 26] ++
        if kindMatches p initial index then [fieldEvent p initial base 27 index 104, event base 28] else []) t)
    (checked : LoopState p initial base (if kindMatches p initial index && idWordMatches p initial index then 29 else 41)
      t index count) :
    Replay base (link initial) s (guardTrace p initial base index) t ∧
      LoopState p initial base (if eligible p initial index then 29 else 41) t index count := by
  have events : guardTrace p initial base index =
      [fieldEvent p initial base 23 index 124] ++
        ([event base 24, fieldEvent p initial base 25 index 125, event base 26] ++
          if kindMatches p initial index then [fieldEvent p initial base 27 index 104, event base 28] else []) := by
    exact congrArg (fun tail => fieldEvent p initial base 23 index 124 :: event base 24 :: tail)
      (if_pos occupied)
  have destination : (if eligible p initial index then (29 : Fin 60) else 41) =
      (if kindMatches p initial index && idWordMatches p initial index then 29 else 41) := by
    unfold eligible
    rw [occupied, Bool.true_and]
  refine ⟨?_, ?_⟩
  · rw [events]
    exact load.raw.append rest
  · rw [destination]
    exact checked

theorem guard_slots {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) {index count' : Nat} (listed : index < slotCount)
    (ready : LoopState p initial base 23 s index count') :
    ∃ t, Replay base (link initial) s (guardTrace p initial base index) t ∧
      LoopState p initial base (if eligible p initial index then 29 else 41) t index count' := by
  obtain ⟨u, load, before, value⟩ := setup_marker entry listed ready
  let marker := (slotData p initial index).marker
  by_cases free : marker = 0#8
  · obtain ⟨t, branch, checked⟩ := after_empty entry before marker free value
    exact ⟨t, finish_empty (marker_inactive marker free) load branch checked⟩
  · obtain ⟨t, rest, checks⟩ := after_occupied entry listed before marker free value
    exact ⟨t, finish_occupied (marker_active marker free) load rest checks⟩

end Discv5.RequestMatch.RISCV64
