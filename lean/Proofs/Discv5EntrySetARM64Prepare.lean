import Proofs.Discv5EntrySetARM64Operations

namespace Discv5.EntrySet.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (pushed savedBytes saved_length setupTrace offset_in)
open Discv5.Zero.ARM64 (Within)
open Discv5.Model.MsgField.ARM64 (writeAt)

set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

def moveArguments (s : State) : State :=
  let a := writeAt (pushed s 6) 19 (s.readReg64 .x0) (sitePC s.pc 8)
  let b := writeAt a 20 (s.readReg64 .x1) (sitePC s.pc 9)
  let c := writeAt b 21 (s.readReg64 .x2) (sitePC s.pc 10)
  let d := writeAt c 22 (s.readReg64 .x3) (sitePC s.pc 11)
  writeAt d 23 (s.readReg64 .x4) (sitePC s.pc 12)

theorem prepare_arguments {s : State} (entry : Entry s) :
    Replay s.pc (continuation s) (pushed s 6) ([7,8,9,10,11].map (marked s)) (moveArguments s) := by
  let a := writeAt (pushed s 6) 19 (s.readReg64 .x0) (sitePC s.pc 8)
  let b := writeAt a 20 (s.readReg64 .x1) (sitePC s.pc 9)
  let c := writeAt b 21 (s.readReg64 .x2) (sitePC s.pc 10)
  let d := writeAt c 22 (s.readReg64 .x3) (sitePC s.pc 11)
  have extent : (savedBytes s 6).length ≤ 96 := Nat.le_of_eq (saved_length s 6)
  have image := caller_image_after_pushes entry (bytes := savedBytes s 6) extent
  have loaded : ImageLoaded s.pc (pushed s 6).mem := by
    simpa only [pushed, State.setPC, State.writeReg64, State.setMem] using image
  have one := move_at (s := pushed s 6) (i := 7) (next := 8) entry loaded entry.running rfl 19 0
    (by decide) rfl (site_add _ _ _ _ (by decide))
  have two := move_at (s := a) (i := 8) (next := 9) entry loaded entry.running rfl 20 1
    (by decide) rfl (site_add _ _ _ _ (by decide))
  have three := move_at (s := b) (i := 9) (next := 10) entry loaded entry.running rfl 21 2
    (by decide) rfl (site_add _ _ _ _ (by decide))
  have four := move_at (s := c) (i := 10) (next := 11) entry loaded entry.running rfl 22 3
    (by decide) rfl (site_add _ _ _ _ (by decide))
  have five := move_at (s := d) (i := 11) (next := 12) entry loaded entry.running rfl 23 4
    (by decide) rfl (site_add _ _ _ _ (by decide))
  exact one.append (two.append (three.append (four.append five)))

theorem setup_frame {s : State} (entry : Entry s) : DataFrame s (moveArguments s).mem := by
  have writable (a : Address)
      (inside : Within (stack s).base (savedBytes s 6).length a) : (stack s).Contains a := by
    obtain ⟨i, hi, rfl⟩ := inside
    rw [saved_length] at hi
    have bound : i < (stack s).size := hi
    exact offset_in (region := stack s) (i := i) (stack_valid entry) bound
  have result := (DataFrame.initial entry).write (stack s).base (savedBytes s 6) (fun a b => .inl (writable a b))
  simpa only [moveArguments, writeAt, pushed, State.setPC, State.writeReg64, State.setMem] using result

theorem move_memory (s : State) : (moveArguments s).mem = s.mem.writeBytes (stack s).base (savedBytes s 6) := by
  simp only [moveArguments, writeAt, pushed, State.setPC, State.writeReg64, State.setMem]
  rfl

theorem saved_count {s : State} (entry : Entry s) :
    (moveArguments s).mem.read64 (countAddress s) = s.mem.read64 (countAddress s) := by
  rw [move_memory]
  apply Discv5.ENREndpoint.ARM64.read64_same
  intro i hi
  have cover : (table s).Contains (countAddress s + BitVec.ofNat 64 i) :=
    offset_in (region := table s) (i := i) (entry.readValid (table s) (by simp [readRegions])) (by
      change i < 8 + capacity * slotSize
      omega)
  exact stack_prefix_outside entry (bytes := savedBytes s 6) (Nat.le_of_eq (saved_length s 6))
    (fun stackHit => entry.stackApart (table s) (by simp) _ stackHit cover)

def scanReady (s : State) : State :=
  writeAt (writeAt (moveArguments s) 25 (s.mem.read64 (countAddress s)) (sitePC s.pc 13))
    24 0 (sitePC s.pc 14)

def prepareTrace (s : State) : List Event :=
  (setupTrace s).map Event.caller ++ ([7,8,9,10,11].map (marked s)) ++
    [.caller ⟨sitePC s.pc 12, some (countAddress s, 8), none⟩, marked s 13]

theorem prepare {s : State} (entry : Entry s) :
    Replay s.pc (continuation s) s (prepareTrace s) (scanReady s) := by
  have frame := setup_frame entry
  have loaded := frame.caller_image entry
  have read : (moveArguments s).mem.canRead (countAddress s) 8 = true := by
    have grant := frame.reads (table s) (by simp [readRegions])
    rw [show (table s).size = 8 + capacity * slotSize from rfl, Discv5.Copy.ARM64.canRead_split] at grant
    exact (Bool.and_eq_true_iff.mp grant).1
  have readStep := word_load_at (s := moveArguments s) (i := 12) (next := 13) entry loaded entry.running rfl
    25 19 (by decide) 496 (countAddress s) rfl read rfl (site_add _ _ _ _ (by decide))
  rw [saved_count entry] at readStep
  let current := writeAt (moveArguments s) 25 (s.mem.read64 (countAddress s)) (sitePC s.pc 13)
  have zero := constant_at (s := current) (i := 13) (next := 14) entry loaded entry.running rfl
    24 0 (by decide) rfl (site_add _ _ _ _ (by decide))
  exact ((setup entry).append (prepare_arguments entry)).append (readStep.append zero)

end Discv5.EntrySet.ARM64
