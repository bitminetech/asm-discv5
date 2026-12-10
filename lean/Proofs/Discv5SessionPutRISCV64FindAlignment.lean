import Proofs.Discv5SessionFindRISCV64Run

namespace Discv5.SessionPut.RISCV64

open Discv5.Baseline
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.SessionFind (slotCount)
open Discv5.SessionFind.RISCV64

def AlignedWords (events : List Access) : Prop :=
  ∀ e ∈ events, ∀ a, e.read = some (a, 8) ∨ e.write = some (a, 8) → a.toNat % 8 = 0

private theorem AlignedWords.append {a b : List Access}
    (left : AlignedWords a) (right : AlignedWords b) : AlignedWords (a ++ b) :=
  fun e listed => (List.mem_append.mp listed).elim (left e) (right e)

private theorem observe_align (site : Site) (pc addr : Address) (aligned : addr.toNat % 8 = 0) :
    AlignedWords [observe pc site addr] := by
  intro e listed a accesses
  obtain rfl := List.mem_singleton.mp listed
  rcases accesses with reading | writing
  · dsimp only [observe] at reading
    split at reading <;> simp_all
  · dsimp only [observe] at writing
    split at writing <;> simp_all

private theorem event_align (base : Address) (i : Fin 55) (addr : Address := 0)
    (aligned : addr.toNat % 8 = 0 := by decide) :
    AlignedWords [event base i addr] := observe_align _ _ _ aligned

private theorem compare_align (base a b : Address) : AlignedWords (compareEvents base a b) := by
  intro e listed addr accesses
  obtain ⟨event, _, rfl⟩ := List.mem_map.mp listed
  rcases accesses with reading | writing
  · cases data : event.data <;> simp [childAccess, data] at reading
  · simp [childAccess] at writing

private theorem field_align (base : Address) (p : Placement) (s : Machine) (i : Nat) (ep : Bool) :
    AlignedWords (probeFieldTrace p s base i ep) := by
  let opening := if ep then [event base 29, event base 30, event base 31]
    else [event base 24, event base 25, event base 26]
  have before : AlignedWords opening := by
    cases ep <;> exact (event_align _ _).append ((event_align _ _).append (event_align _ _))
  have comparison : AlignedWords (event base (compareSite ep) ::
      compareEvents base (slotAddress (table p s) i + fieldOffset ep) (peer s ep)) :=
    (event_align _ _).append (compare_align _ _ _)
  exact (before.append comparison).append (event_align _ _)

private theorem probe_align {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (i : Nat) (bound : i < slotCount) : AlignedWords (probeTrace p s base i) := by
  unfold probeTrace
  apply AlignedWords.append
  · exact (event_align base 22 _ (marker_aligned entry bound)).append (event_align base 23)
  · split
    · apply (field_align _ _ _ _ _).append
      split
      · exact field_align _ _ _ _ _
      · intro e listed
        simp at listed
    · intro e listed
      simp at listed

private theorem scan_align {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (i n : Nat) (bound : i + n ≤ slotCount) : AlignedWords (scanTrace p s base i n) := by
  induction n generalizing i with
  | zero => exact event_align _ _
  | succ n ih =>
    unfold scanTrace
    apply (probe_align entry i (by omega)).append
    split
    · exact (event_align _ _).append (event_align _ _)
    · exact ((event_align _ _).append ((event_align _ _).append (event_align _ _))).append
        (ih (i + 1) (by omega))

theorem find_aligned_words {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    AlignedWords (fullTrace p s base) := by
  have spill (i : Nat) (bound : i < 13) : (spillSlot s i).toNat % 8 = 0 :=
    (spill_slot entry i bound).2
  have spills (n : Nat) (fit : n ≤ 13) : AlignedWords (spillsTrace s base n fit) := by
    induction n with
    | zero => exact event_align _ _
    | succ n ih => exact (ih (by omega)).append (event_align _ _ _ (spill n (by omega)))
  have prepared : AlignedWords (prepareTrace s base) := by
    unfold prepareTrace
    apply (spills 13 (by decide)).append
    exact (event_align _ _).append ((event_align _ _).append ((event_align _ _).append
      ((event_align _ _ _ entry.contextAligned).append ((event_align _ _).append
        ((event_align _ _).append ((event_align _ _).append (event_align _ _)))))))
  have restored : AlignedWords (restoreTrace s base 13 (by decide)) := by
    intro e listed
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp listed
    exact observe_align _ _ _ (spill i i.isLt) _ (List.mem_singleton_self _)
  have ending : AlignedWords (exitTrace s base) :=
    restored.append ((observe_align _ _ 0 (by decide)).append (observe_align _ _ 0 (by decide)))
  exact (prepared.append (scan_align entry 0 slotCount (by omega))).append ending

end Discv5.SessionPut.RISCV64
