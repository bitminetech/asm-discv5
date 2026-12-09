import Proofs.Discv5WakeupRISCV64Scalar

namespace Discv5.Wakeup.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement Access)

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

inductive Selection where | refresh | request

def Selection.compare : Selection → Index
  | .refresh => 10 | .request => 22
def Selection.negate : Selection → Index
  | .refresh => 11 | .request => 23
def Selection.diff : Selection → Index
  | .refresh => 12 | .request => 24
def Selection.mask : Selection → Index
  | .refresh => 13 | .request => 25
def Selection.select : Selection → Index
  | .refresh => 14 | .request => 26
def Selection.next : Selection → Index
  | .refresh => 15 | .request => 27

def Selection.events (group : Selection) (base : Address) : List Access :=
  [event base group.compare, event base group.negate, event base group.diff,
    event base group.mask, event base group.select]

theorem Gpr.read_prepared (s : Machine) (base : Address) (i : Index) (reg : Gpr) :
    reg.read (prepared base i s) = reg.read s := by
  cases reg <;> simp (config := {decide := true}) only [Gpr.read, prepared, read_put_other]

theorem Gpr.read_result (s : Machine) (base : Address) (i : Index) (reg : Gpr) (value next : Address)
    (nonzero : reg ≠ .zero) : reg.read (writeAdvance base i s reg value next) = some value := by
  cases reg <;> simp (config := {decide := true}) [Gpr.read, Gpr.write, writeAdvance, prepared, read_put_other, read_put] at *

set_option maxHeartbeats 3000000 in
set_option linter.unusedSimpArgs false in
theorem Gpr.read_other (s : Machine) (base : Address) (i : Index) (reg dst : Gpr) (value next : Address)
    (different : reg ≠ dst) : reg.read (writeAdvance base i s dst value next) = reg.read s := by
  cases reg <;> cases dst <;>
    simp (config := {decide := true}) [Gpr.read, Gpr.write, writeAdvance, prepared, read_put_other] at *

theorem advance_mem (s : Machine) (base : Address) (i : Index) (reg : Gpr) (value next : Address) :
    (writeAdvance base i s reg value next).mem = s.mem := by
  cases reg <;> rfl

theorem Selection.run {p : Placement} {initial s : Machine} {base : Address} (group : Selection)
    (entry : FrameEntry p initial base) (cursor : Cursor p initial base group.compare s)
    (current candidate : Address) (haveCurrent : Gpr.read s .s0 = some current)
    (haveCandidate : Gpr.read s .a4 = some candidate) :
    ∃ t, Replay base (link initial) s (group.events base) t ∧ Cursor p initial base group.next t ∧
      Gpr.read t .s0 = some (if candidate < current then candidate else current) ∧ t.mem = s.mem ∧
      ∀ reg : Gpr, reg ≠ .s0 → reg ≠ .a3 → reg ≠ .a4 → reg.read t = reg.read s := by
  let comparison := Binary.sltu.value candidate current
  obtain ⟨first, cursor1⟩ := cursor.binaryAt (j:=group.negate) entry .sltu .a3 .a4 .s0 candidate current
    ((Gpr.read_prepared _ _ _ _).trans haveCandidate) ((Gpr.read_prepared _ _ _ _).trans haveCurrent)
    (by cases group <;> rfl) (by cases group <;> rfl)
  let a := writeAdvance base group.compare s .a3 comparison (sitePC base group.negate)
  have compared : Gpr.read a .a3 = some comparison := Gpr.read_result _ _ _ _ _ _ (by decide)
  obtain ⟨second, cursor2⟩ := cursor1.binaryAt (j:=group.diff) entry .sub .a3 .zero .a3 0 comparison
    rfl ((Gpr.read_prepared _ _ _ _).trans compared) (by cases group <;> rfl) (by cases group <;> rfl)
  let b := writeAdvance base group.negate a .a3 (0-comparison) (sitePC base group.diff)
  have bCurrent : Gpr.read b .s0 = some current := by
    unfold b a
    rw [Gpr.read_other _ _ _ _ _ _ _ (by decide), Gpr.read_other _ _ _ _ _ _ _ (by decide)]
    exact haveCurrent
  have bCandidate : Gpr.read b .a4 = some candidate := by
    unfold b a
    rw [Gpr.read_other _ _ _ _ _ _ _ (by decide), Gpr.read_other _ _ _ _ _ _ _ (by decide)]
    exact haveCandidate
  obtain ⟨third, cursor3⟩ := cursor2.binaryAt (j:=group.mask) entry .xor .a4 .a4 .s0 candidate current
    ((Gpr.read_prepared _ _ _ _).trans bCandidate) ((Gpr.read_prepared _ _ _ _).trans bCurrent)
    (by cases group <;> rfl) (by cases group <;> rfl)
  let c := writeAdvance base group.diff b .a4 (candidate ^^^ current) (sitePC base group.mask)
  have diff : Gpr.read c .a4 = some (candidate ^^^ current) := Gpr.read_result _ _ _ _ _ _ (by decide)
  have mask : Gpr.read c .a3 = some (0-comparison) := by
    unfold c
    rw [Gpr.read_other _ _ _ _ _ _ _ (by decide)]
    exact Gpr.read_result _ _ _ _ _ _ (by decide)
  obtain ⟨fourth, cursor4⟩ := cursor3.binaryAt (j:=group.select) entry .and .a4 .a4 .a3
    (candidate ^^^ current) (0-comparison) ((Gpr.read_prepared _ _ _ _).trans diff)
    ((Gpr.read_prepared _ _ _ _).trans mask) (by cases group <;> rfl) (by cases group <;> rfl)
  let selected := (candidate ^^^ current) &&& (0-comparison)
  let d := writeAdvance base group.mask c .a4 selected (sitePC base group.select)
  have dCurrent : Gpr.read d .s0 = some current := by
    unfold d c
    rw [Gpr.read_other _ _ _ _ _ _ _ (by decide), Gpr.read_other _ _ _ _ _ _ _ (by decide)]
    exact bCurrent
  have dSelect : Gpr.read d .a4 = some selected := Gpr.read_result _ _ _ _ _ _ (by decide)
  obtain ⟨fifth, final⟩ := cursor4.binaryAt (j:=group.next) entry .xor .s0 .s0 .a4 current selected
    ((Gpr.read_prepared _ _ _ _).trans dCurrent) ((Gpr.read_prepared _ _ _ _).trans dSelect)
    (by cases group <;> rfl) (by cases group <;> rfl)
  let t := writeAdvance base group.select d .s0 (current ^^^ selected) (sitePC base group.next)
  have deadline : current ^^^ selected = if candidate < current then candidate else current :=
    mask_min current candidate
  refine ⟨t, first.append (second.append (third.append (fourth.append fifth))), final, ?_, ?_, ?_⟩
  · exact (Gpr.read_result _ _ _ _ _ _ (by decide)).trans (congrArg some deadline)
  · simp only [t, d, c, b, a, advance_mem]
  · intro reg time mask cand
    unfold t d c b a
    rw [Gpr.read_other _ _ _ _ _ _ _ time, Gpr.read_other _ _ _ _ _ _ _ cand,
      Gpr.read_other _ _ _ _ _ _ _ cand, Gpr.read_other _ _ _ _ _ _ _ mask,
      Gpr.read_other _ _ _ _ _ _ _ mask]

end Discv5.Wakeup.RISCV64
