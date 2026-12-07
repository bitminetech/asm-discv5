import Proofs.Discv5ChallengeFindRISCV64Scan
import Proofs.Discv5ChallengeFindRISCV64Return
import Proofs.Discv5ChallengeFindRISCV64Deterministic
import Requirements.Discv5ChallengeFindRISCV64

namespace Discv5.ChallengeFind.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view patchWord patch_word_outside)
open Discv5.Model.ByteEqual.RISCV64 (region_contains_offset)

set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

def fullTrace (p : Placement) (s : Machine) (base : Address) : List Access :=
  prepareTrace s base ++ scanTrace p s base slotCount 0 none ++ exitTrace s base

private theorem probe_field_length (p : Placement) (s : Machine) (base : Address) (i : Nat) (ep : Bool) :
    (probeFieldTrace p s base i ep).length = 297 := by
  cases ep <;> simp [probeFieldTrace, compareEvents, Discv5.Model.ByteEqual.RISCV64.callTrace_length]

private theorem round_bound (p : Placement) (s : Machine) (base : Address) (i : Nat) (spare : Spare) :
    (roundTrace p s base i spare).length ≤ 610 := by
  have age : (expiryTrace p s base i).length ≤ 6 := by
    by_cases empty : (slotData p s i).sent = 0#64 <;>
      by_cases ex : expired (clock p s) (slotData p s i) = true <;> simp [expiryTrace, empty, ex]
  have probe : (matchTrace p s base i).length ≤ 596 := by
    cases id : fieldMatches p s i false <;> cases ep : fieldMatches p s i true <;>
      simp [matchTrace, probe_field_length, id, ep]
  have free : (freeTrace p s base spare).length ≤ 4 := by
    cases spare with
    | none => simp [freeTrace]
    | some pair =>
      by_cases h : pair.2 = 0#64 <;> simp [freeTrace, h]
  have used : (occupiedTrace p s base i spare).length ≤ 7 := by
    cases spare with
    | none => simp [occupiedTrace]
    | some pair =>
      by_cases h : pair.2 = 0#64 <;> by_cases old : (slotData p s i).sent < pair.2 <;>
        simp [occupiedTrace, h, old]
  unfold roundTrace
  by_cases h : usable p s i = true <;> by_cases m : matchBoth p s i = true <;>
    simp [h, m] <;> omega

private theorem scan_bound (p : Placement) (s : Machine) (base : Address) (count i : Nat) (spare : Spare) :
    (scanTrace p s base count i spare).length ≤ 613 * count + 3 := by
  induction count generalizing i spare with
  | zero => by_cases h : any s = 0#64 <;> simp [scanTrace, choiceTrace, h]
  | succ count ih =>
    unfold scanTrace
    have round := round_bound p s base i spare
    split
    · simp only [List.length_append, List.length_nil]
      omega
    · simp only [List.length_append, advanceTrace, List.length_cons, List.length_nil]
      have later := ih (i+1) (remember spare i (currentSent p s i))
      omega

theorem trace_bound (p : Placement) (s : Machine) (base : Address) :
    (fullTrace p s base).length ≤ 20000 := by
  have prep : (prepareTrace s base).length = 26 := rfl
  have tail : (exitTrace s base).length = 15 := rfl
  have scan := scan_bound p s base slotCount 0 none
  rw [fullTrace, List.length_append, List.length_append, prep, tail]
  change (scanTrace p s base slotCount 0 none).length ≤ 19619 at scan
  omega

private theorem spills_read_sent {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (n : Nat) (fit : n ≤ 13) (i : Nat) (listed : i < slotCount) :
    mappedBytes (view p (spillMemory p s n)) (sentAddress p s i) 8 = (slotData p s i).sent := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← ih (by omega)]
    apply mappedBytes_equal
    intro j inside
    apply congrArg (fun b : Option (BitVec 8) => b.getD 0)
    let phys := p.physical (sentAddress p s i + BitVec.ofNat 64 j)
    change (patchWord (spillMemory p s n) (p.physical (spillSlot s n)) _).mem[phys.toNat]? =
      (spillMemory p s n).mem[phys.toNat]?
    apply patch_word_outside
    intro k hk
    have hit := (spill_slot entry n (by omega)).1 k hk
    have source := table_span entry listed (off := 64) (width := 8) (by decide) j inside
    rw [← entry.platform.contiguous _ (spill_slot entry n (by omega)).1
      (spill_slot entry n (by omega)).2 k hk]
    exact entry.platform.disjoint _ _ (.inr (.inr (.inl source))) hit

private theorem cleared_list {p : Placement} {s start : Machine} {base : Address} (entry : Entry p s base)
    (indices : List Nat) (all : ∀ i ∈ indices, i < slotCount) (j : Nat) (listed : j < slotCount) :
    mappedBytes (view p (clearList p s start indices)) (sentAddress p s j) 8 =
      if j ∈ indices then 0 else mappedBytes (view p start) (sentAddress p s j) 8 := by
  induction indices generalizing start with
  | nil => simp [clearList]
  | cons i tail ih =>
    change mappedBytes (view p (clearList p s (clearSent p s start i) tail)) (sentAddress p s j) 8 = _
    rw [ih (fun a h => all a (List.mem_cons_of_mem _ h)),
      clear_read_sent entry (all i (List.mem_cons_self ..)) listed]
    by_cases jTail : j ∈ tail <;> by_cases eq : j = i <;> simp [jTail, eq]

private theorem cleared_valid (p : Placement) (s : Machine) (count i : Nat) (spare : Spare)
    (valid : i + count ≤ slotCount) : ∀ j ∈ (scanResult p s count i spare).cleared, j < slotCount := by
  induction count generalizing i spare with
  | zero => simp [scanResult, search]
  | succ count ih =>
    rw [result_step]
    split
    · simp
    · simp only
      split
      · intro j member
        rcases List.mem_cons.mp member with eq | later
        · omega
        · exact ih _ _ (by omega) _ later
      · exact ih _ _ (by omega)

structure Verified (p : Placement) (s t : Machine) (base : Address) : Prop where
  completed : Completed base s t (fullTrace p s base)
  result : t.regs.get? .x10 = some (resultAddress p s)
  cleared : ∀ i < slotCount, mappedBytes (view p t) (sentAddress p s i) 8 =
        if i ∈ (referenceResult p s).cleared then 0 else (slotData p s i).sent
  abi : ABI s t
  frame : Frame p s t

theorem verified {p : Placement} {s : Machine} {base : Address}
    (callee : CheckedCompare) (entry : Entry p s base) : ∃ t, Verified p s t base := by
  obtain ⟨start, prefixRun, ready, spare, memory⟩ := prepare entry
  have fresh (i : Nat) (_ : 0 ≤ i) (listed : i < slotCount) :
      mappedBytes (view p start) (sentAddress p s i) 8 = (slotData p s i).sent := by
    unfold view
    rw [memory]
    exact spills_read_sent entry 13 (by decide) i listed
  have first : SpareOK p s start 0 none :=
    ⟨spare, by simp, by simp⟩
  obtain ⟨before, body, exit, result, clears⟩ := scan callee entry slotCount 0 none (by decide) ready first fresh
  obtain ⟨last, tail, frame, returned, output, stack, saves, unchanged⟩ :=
    exit_challenge_find entry exit.frame exit.pc exit.stack exit.memory
  refine ⟨last, ⟨(prefixRun.raw.append body).append tail.raw, returned⟩, output.trans result,
    ?_, ⟨returned, stack, saves, frame.stable.1⟩, frame⟩
  intro i listed
  change _ = if i ∈ (scanResult p s slotCount 0 none).cleared then 0 else _
  unfold view
  rw [unchanged, clears]
  change mappedBytes (view p (clearList p s start _)) (sentAddress p s i) 8 = _
  rw [cleared_list entry _ (cleared_valid p s slotCount 0 none (by decide)) i listed, fresh i (by omega) listed]

theorem verified_completed {p : Placement} {s t : Machine} {base : Address} {events : List Access}
    (callee : CheckedCompare) (entry : Entry p s base) (run : Completed base s t events) :
    Verified p s t base ∧ events = fullTrace p s base := by
  obtain ⟨expected, witness⟩ := verified callee entry
  obtain ⟨rfl, traceEq⟩ := run.1.unique entry witness.completed.1 run.2 witness.completed.2
  exact ⟨witness, traceEq⟩

end Discv5.ChallengeFind.RISCV64
