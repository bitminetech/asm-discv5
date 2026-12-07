import Proofs.Discv5ChallengeFindARM64Round

namespace Discv5.ChallengeFind.ARM64

open Arm64 Discv5.Baseline

set_option maxRecDepth 5000
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

def advanceTrace (s : State) : List Access := [event s.pc 52, event s.pc 53, event s.pc 54]

def scanTrace (s : State) : Nat → Nat → Spare → List Access
  | 0, _, _ => choiceTrace s
  | count + 1, i, spare =>
    roundTrace s i spare ++
      if hit s i then [] else advanceTrace s ++ scanTrace s count (i + 1) (remember spare i (currentSent s i))

def searchFrom (s : State) (count i : Nat) (spare : Spare) : Result :=
  search (slotData s) (request s) (endpointBytes s) (clock s) (any s) count i spare

def clearedNow (s : State) (i : Nat) : List Nat :=
  if expired (clock s) (slotData s i) then [i] else []

theorem search_unroll (s : State) (count i : Nat) (spare : Spare) :
    searchFrom s (count + 1) i spare =
      if hit s i then ⟨some i, []⟩
      else let tail := searchFrom s count (i + 1) (remember spare i (currentSent s i))
           ⟨tail.selected, clearedNow s i ++ tail.cleared⟩ := by
  unfold searchFrom hit usable currentSent clearedNow matchBoth
  rw [search.eq_2]
  rw [field_id, field_endpoint]
  cases time : expired (clock s) (slotData s i) <;>
    cases used : ((slotData s i).sent != 0#64) <;>
    cases id : matchesID (request s) (slotData s i) <;>
    cases ep : matchesEndpoint (endpointBytes s) (slotData s i) <;>
    simp [time, used, id, ep]

theorem sentAfter_fold (initial : State) (history : List Nat) (i : Nat) :
    sentAfter initial (clearedMemory initial history) i = clearedMemory initial (history ++ clearedNow initial i) := by
  unfold sentAfter clearedNow
  split
  · exact (clearedMemory_add initial history i).symm
  · rw [List.append_nil]

theorem hit_not_expired {s : State} {i : Nat} (yes : hit s i = true) :
    clearedNow s i = [] := by
  have live := (Bool.and_eq_true_iff.mp yes).1
  have time : expired (clock s) (slotData s i) = false :=
    usable_not_expired live
  simp [clearedNow, time]

theorem scan {initial : State} (callee : CheckedCompare) (entry : Entry initial) :
    ∀ count i s (spare : Spare) (history : List Nat),
    i + count ≤ slotCount → (∀ j ∈ history, j < i) → s.mem = clearedMemory initial history →
    SpareOK initial s i spare → LoopState initial s (if count = 0 then 55 else 21) i count →
    ∃ t, Replay initial.pc (returnPC initial) s (scanTrace initial count i spare) t ∧
      Cursor initial 58 t ∧
      t.readReg64 .x0 = addressResult initial (searchFrom initial count i spare).selected ∧
      t.mem = clearedMemory initial (history ++ (searchFrom initial count i spare).cleared) := by
  intro count
  induction count with
  | zero =>
    intro i s spare history fit sorted memory valid loop
    obtain ⟨t, path, c, mem, ret⟩ := pick_spare entry loop spare valid.reg
    exact ⟨t, path, c, ret, by simpa only [searchFrom, search, List.append_nil] using mem.trans memory⟩
  | succ count ih =>
    intro i s spare history fit sorted memory valid loop
    have listed : i < slotCount := by omega
    have untouched : s.mem.read64 (sentAddress initial i) = (slotData initial i).sent := by
      rw [memory, cleared_read_sent entry listed history (fun j hj => by have := sorted j hj; omega)]
      rw [if_neg (fun inside => Nat.lt_irrefl i (sorted i inside))]
    obtain ⟨u, first, mem, result⟩ := scan_round callee entry listed loop untouched spare valid
    have newMem : u.mem = clearedMemory initial (history ++ clearedNow initial i) := by
      rw [mem, memory, sentAfter_fold]
    cases decision : hit initial i
    · rw [decision] at result
      obtain ⟨v, rest, next, same, kept⟩ := advanceScan entry fit result.1
      have prev (j : Nat) (hj : j ∈ history ++ clearedNow initial i) : j < i + 1 := by
        rcases List.mem_append.mp hj with before | now
        · exact Nat.lt_succ_of_lt (sorted _ before)
        · unfold clearedNow at now
          split at now
          · obtain rfl := List.mem_singleton.mp now
            omega
          · contradiction
      obtain ⟨t, later, after, value, finalMem⟩ := ih (i + 1) v _ _ (by omega) prev (same.trans newMem)
        (result.2.transport kept same) next
      refine ⟨t, ?_, after, ?_, ?_⟩
      · simpa only [scanTrace, decision, Bool.false_eq_true, if_false, advanceTrace, List.append_assoc] using
          first.append (rest.append later)
      · simpa only [search_unroll, decision, Bool.false_eq_true, if_false] using value
      · simpa only [search_unroll, decision, Bool.false_eq_true, if_false, List.append_assoc] using finalMem
    · rw [decision] at result
      refine ⟨u, ?_, result.1, ?_, ?_⟩
      · simpa only [scanTrace, decision, Bool.true_eq, if_true, List.append_nil] using first
      · simpa [search_unroll, decision, addressResult] using result.2
      · rw [search_unroll, decision, if_pos rfl, List.append_nil]
        simpa only [hit_not_expired decision, List.append_nil] using newMem

end Discv5.ChallengeFind.ARM64
