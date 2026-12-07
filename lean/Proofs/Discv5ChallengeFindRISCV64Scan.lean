import Proofs.Discv5ChallengeFindRISCV64Round
import Proofs.Discv5ChallengeFindRISCV64Advance

namespace Discv5.ChallengeFind.RISCV64

open LeanRV64D
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view patchWord patch_word_outside)

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

def scanResult (p : Placement) (s : Machine) (count index : Nat) (spare : Spare) : Result :=
  search (slotData p s) (inputBytes p s false) (inputBytes p s true)
    (clock p s) (any s) count index spare

def advanceTrace (base : Address) : List Access := [event base 55, event base 56, event base 57]

def scanTrace (p : Placement) (s : Machine) (base : Address) : Nat → Nat → Spare → List Access
  | 0, _, _ => choiceTrace s base
  | count + 1, i, spare => roundTrace p s base i spare ++
    if hit p s i then [] else advanceTrace base ++
      scanTrace p s base count (i+1) (remember spare i (currentSent p s i))

def clearList (p : Placement) (initial start : Machine) (indices : List Nat) : Machine :=
  indices.foldl (clearSent p initial) start

theorem clearList_mem {p : Placement} {initial a b : Machine} (equal : a.mem = b.mem) (indices : List Nat) :
    (clearList p initial a indices).mem = (clearList p initial b indices).mem := by
  induction indices generalizing a b with
  | nil => exact equal
  | cons i tail ih => exact ih (clearMem_congr equal i)

theorem result_step (p : Placement) (s : Machine) (count i : Nat) (spare : Spare) :
    scanResult p s (count+1) i spare =
      if hit p s i then ⟨some i, []⟩ else
        let later := scanResult p s count (i+1) (remember spare i (currentSent p s i))
        ⟨later.selected, if expired (clock p s) (slotData p s i) then i :: later.cleared else later.cleared⟩ := by
  unfold scanResult
  rw [search]
  by_cases ex : expired (clock p s) (slotData p s i) = true
  · simp [ex, hit, usable, currentSent]
  · have active : expired (clock p s) (slotData p s i) = false := Bool.eq_false_iff.mpr ex
    have paths :
        ((slotData p s i).sent != 0 && matchesID (inputBytes p s false) (slotData p s i) &&
          matchesEndpoint (inputBytes p s true) (slotData p s i)) = hit p s i := by
      simp only [hit, usable, active, Bool.not_false, Bool.and_true, Bool.and_assoc]
      rfl
    simp only [ex, paths, currentSent]
    by_cases matched : hit p s i = true <;> simp [matched]


theorem scan {p : Placement} {initial : Machine} {base : Address}
    (callee : CheckedCompare) (entry : Entry p initial base) (count i : Nat) (spare : Spare)
    (valid : i + count ≤ slotCount) {s : Machine}
    (ready : LoopState p initial base (if count = 0 then 58 else 26) s i count)
    (old : SpareOK p initial s i spare)
    (unvisited : ∀ j, i ≤ j → j < slotCount →
      mappedBytes (view p s) (sentAddress p initial j) 8 = (slotData p initial j).sent) :
    ∃ t, Replay base (link initial) s (scanTrace p initial base count i spare) t ∧
      Cursor p initial base 61 t ∧
      t.regs.get? .x10 = some (addressResult p initial (scanResult p initial count i spare).selected) ∧
      t.mem = (clearList p initial s (scanResult p initial count i spare).cleared).mem := by
  induction count generalizing s i spare with
  | zero =>
    obtain ⟨t, executed, next, memory, result⟩ := pick_spare entry ready spare old.reg
    exact ⟨t, executed.raw, next, result, memory⟩
  | succ count ih =>
    have listed : i < slotCount := by omega
    have start : LoopState p initial base 26 s i (count+1) := ready
    obtain ⟨mid, round, memory, next⟩ := scan_round callee entry listed start (unvisited i (by omega) listed) spare old
    rw [result_step]
    by_cases matched : hit p initial i = true
    · have noExpiry : expired (clock p initial) (slotData p initial i) = false :=
        usable_not_expired ((Bool.and_eq_true_iff.mp matched).1)
      rw [if_pos matched]
      rw [if_pos matched] at next
      exact ⟨mid, by simpa [scanTrace, matched] using round, next.1, next.2,
        by simpa [sentAfter, noExpiry, clearList] using memory⟩
    · rw [if_neg matched]
      rw [if_neg matched] at next
      obtain ⟨n, step, cursor, mem, reserve⟩ := advanceScan entry valid next.1
      have remaining : ∀ j, i+1 ≤ j → j < slotCount →
          mappedBytes (view p n) (sentAddress p initial j) 8 = (slotData p initial j).sent := by
        intro j after inside
        unfold view
        rw [mem, memory]
        change mappedBytes (view p (sentAfter p initial s i)) (sentAddress p initial j) 8 = _
        unfold sentAfter
        split
        · rw [clear_read_sent entry listed inside, if_neg (by omega : j ≠ i)]
          exact unvisited j (by omega) inside
        · exact unvisited j (by omega) inside
      let nextSpare := remember spare i (currentSent p initial i)
      have spareKept : SpareOK p initial n (i+1) nextSpare :=
        next.2.transport reserve (fun _ _ => by unfold view; rw [mem])
      obtain ⟨t, rest, done, result, output⟩ :=
        ih (i+1) nextSpare (by omega) cursor spareKept remaining
      refine ⟨t, ?_, done, result, ?_⟩
      · simpa [scanTrace, matched, advanceTrace, List.append_assoc] using round.append (step.raw.append rest)
      · rw [output]
        have agree := mem.trans memory
        split
        · rename_i ex
          rw [sentAfter, if_pos ex] at agree
          exact clearList_mem agree _
        · rename_i ex
          rw [sentAfter, if_neg ex] at agree
          exact clearList_mem agree _

end Discv5.ChallengeFind.RISCV64
