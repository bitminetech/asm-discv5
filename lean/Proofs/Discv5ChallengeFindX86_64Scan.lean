import Proofs.Discv5ChallengeFindX86_64Round

namespace Discv5.ChallengeFind.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress)

set_option maxRecDepth 5000
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false

def advanceTrace (s : Cpu) : List Access := [event s.rip 54, event s.rip 55, event s.rip 56]

def scanTrace (s : Cpu) : Nat → Nat → Spare → List Access
  | 0, _, _ => choiceTrace s
  | count + 1, i, spare =>
    roundTrace s i spare ++
      if hit s i then [] else advanceTrace s ++ scanTrace s count (i + 1) (remember spare i (currentSent s i))

def searchFrom (s : Cpu) (count i : Nat) (spare : Spare) : Result :=
  search (slotData s) (request s) (endpointBytes s) (clock s) (any s) count i spare

def clearedNow (s : Cpu) (i : Nat) : List Nat :=
  if expired (clock s) (slotData s i) then [i] else []

theorem search_unroll (s : Cpu) (count i : Nat) (spare : Spare) :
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

theorem hit_not_expired {s : Cpu} {i : Nat} (yes : hit s i = true) :
    clearedNow s i = [] := by
  have live := (Bool.and_eq_true_iff.mp yes).1
  have time : expired (clock s) (slotData s i) = false :=
    usable_not_expired live
  simp [clearedNow, time]

def SentMatches (initial : Cpu) (m : Mem) (cleared : List Nat) : Prop :=
  ∀ j < slotCount, m.readSize .q (sentAddress initial j) =
    if j ∈ cleared then 0#64 else (slotData initial j).sent

theorem SentMatches.after {a : Authority} {initial : Cpu} (entry : Entry a initial)
    {m n : Mem} {i : Nat} (listed : i < slotCount) {history : List Nat}
    (before : SentMatches initial m history)
    (after : ∀ j < slotCount, n.readSize .q (sentAddress initial j) =
      (sentAfter initial m i).readSize .q (sentAddress initial j)) :
    SentMatches initial n (history ++ clearedNow initial i) := by
  intro j valid
  rw [after j valid, sentAfter, clearedNow]
  split
  · rw [clear_read_sent entry listed valid, before j valid]
    simp only [List.mem_append, List.mem_singleton]
    by_cases last : j = i <;> by_cases earlier : j ∈ history <;> simp [last, earlier]
  · simpa using before j valid

theorem scan {a : Authority} {initial : Cpu} (callee : CheckedCompare) (entry : Entry a initial) :
    ∀ count i s (spare : Spare) (history : List Nat),
    i + count ≤ slotCount → (∀ j ∈ history, j < i) → SentMatches initial s.mem history →
    SpareOK initial s i spare → LoopState initial s (if count = 0 then 57 else 18) i count →
    ∃ t, Replay initial.rip (continuation initial) s (scanTrace initial count i spare) t ∧
      Cursor initial 61 t ∧ t.regs.rsp = spillAddress initial 9 ∧
      t.regs.rax = addressResult initial (searchFrom initial count i spare).selected ∧
      SentMatches initial t.mem (history ++ (searchFrom initial count i spare).cleared) := by
  intro count
  induction count with
  | zero =>
    intro i s spare history fit sorted memory valid loop
    obtain ⟨t, path, c, rsp, mem, ret⟩ := pick_spare entry loop spare valid.reg
    exact ⟨t, path, c, rsp, ret, by simpa only [searchFrom, search, List.append_nil, mem] using memory⟩
  | succ count ih =>
    intro i s spare history fit sorted memory valid loop
    have listed : i < slotCount := by omega
    have untouched : s.mem.readSize .q (sentAddress initial i) = (slotData initial i).sent := by
      rw [memory i listed, if_neg (fun inside => Nat.lt_irrefl i (sorted i inside))]
    obtain ⟨u, first, mem, result⟩ := scan_round callee entry listed loop untouched spare valid
    have newMem := SentMatches.after entry listed memory mem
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
      obtain ⟨t, later, cursor, rsp, value, finalMem⟩ := ih (i + 1) v _ _ (by omega) prev (same.symm ▸ newMem)
        (result.2.transport kept (fun _ _ => by rw [same])) next
      refine ⟨t, ?_, cursor, rsp, ?_, ?_⟩
      · simpa only [scanTrace, decision, Bool.false_eq_true, if_false, advanceTrace, List.append_assoc] using
          first.append (rest.append later)
      · simpa only [search_unroll, decision, Bool.false_eq_true, if_false] using value
      · simpa only [search_unroll, decision, Bool.false_eq_true, if_false, List.append_assoc] using finalMem
    · rw [decision] at result
      refine ⟨u, ?_, result.1, result.2.1, ?_, ?_⟩
      · simpa only [scanTrace, decision, Bool.true_eq, if_true, List.append_nil] using first
      · simpa [search_unroll, decision, addressResult] using result.2.2
      · rw [search_unroll, decision, if_pos rfl, List.append_nil]
        simpa only [hit_not_expired decision, List.append_nil] using newMem

end Discv5.ChallengeFind.X86_64
