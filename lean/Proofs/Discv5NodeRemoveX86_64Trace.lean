import Proofs.Discv5NodeRemoveX86_64Run

namespace Discv5.Model.NodeRemove.X86_64
open X86 Discv5.Baseline
open Discv5.Reference.NodeCount (Slot slotAddress slots)
open Discv5.Reference.NodeRemove (qualifies scan scan_congr scan_index)

theorem scanTrace_bound (base table : Address) (data : Nat → Slot) (bucket : BitVec 8)
    (i fuel : Nat) : (scanTrace base table data bucket i fuel).length ≤ fuel * 14 := by
  induction fuel generalizing i with
  | zero => simp [scanTrace]
  | succ fuel ih =>
    have body : (bodyTrace base table data bucket i (scan data bucket i)).length ≤ 11 := by
      by_cases marker : (data i).marker = 2#8
      · by_cases label : (data i).bucket = bucket
        · cases scan data bucket i with
          | none => simp [bodyTrace, marker, label, noAccess]
          | some old =>
            by_cases younger : (data i).added.ult (data old).added = true <;>
              simp [bodyTrace, marker, label, younger, noAccess]
        · simp [bodyTrace, marker, label, noAccess]
      · simp [bodyTrace, marker, noAccess]
    have later := ih (i + 1)
    simp only [scanTrace, roundTrace, List.length_append, noAccess, List.length_map,
      List.length_cons, List.length_nil]
    omega

theorem noAccess_empty (base : Address) (sites : List (Fin 31)) :
    (noAccess base sites).filterMap Prod.snd = [] := by
  induction sites with
  | nil => rfl
  | cons _ rest ih => exact ih

theorem scanBody_reads (base table : Address) (data : Nat → Slot) (bucket : BitVec 8)
    (i : Nat) (best : Option Nat) (access : Access)
    (found : access ∈ (bodyTrace base table data bucket i best).filterMap Prod.snd) :
    access = .read (slotAddress table i + 104#64) 1 ∨
    access = .read (slotAddress table i + 105#64) 1 ∨
    access = .read (slotAddress table i + 120#64) 8 ∨
    ∃ old, best = some old ∧ access = .read (slotAddress table old + 120#64) 8 := by
  unfold bodyTrace at found
  dsimp only at found
  by_cases marker : (data i).marker = 2#8
  · by_cases label : (data i).bucket = bucket
    · cases best with
      | none =>
        simp [marker, label, noAccess_empty] at found
        exact found.elim Or.inl (fun h => .inr (.inl h))
      | some old =>
        simp [marker, label, noAccess_empty] at found
        rcases found with h | h | h | h
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr (.inl h))
        · exact .inr (.inr (.inr ⟨old, rfl, h⟩))
    · simp [marker, label, noAccess_empty] at found
      exact found.elim Or.inl (fun h => .inr (.inl h))
  · simp [marker, noAccess_empty] at found
    exact .inl found

theorem scanTrace_reads (base table : Address) (data : Nat → Slot) (bucket : BitVec 8)
    (i fuel : Nat) (bounded : i + fuel ≤ slots) (access : Access)
    (found : access ∈ (scanTrace base table data bucket i fuel).filterMap Prod.snd) :
    ∃ index < slots, access = .read (slotAddress table index + 104#64) 1 ∨
      access = .read (slotAddress table index + 105#64) 1 ∨
      access = .read (slotAddress table index + 120#64) 8 := by
  induction fuel generalizing i with
  | zero => simp [scanTrace] at found
  | succ fuel ih =>
    simp only [scanTrace, List.filterMap_append, roundTrace, noAccess_empty, List.append_nil,
      List.mem_append] at found
    rcases found with current | later
    · have info := scanBody_reads base table data bucket i (scan data bucket i) access current
      rcases info with mark | lab | age | ⟨old, selected, age⟩
      · exact ⟨i, by omega, .inl mark⟩
      · exact ⟨i, by omega, .inr (.inl lab)⟩
      · exact ⟨i, by omega, .inr (.inr age)⟩
      · exact ⟨old, Nat.lt_trans (scan_index selected) (by omega), .inr (.inr age)⟩
    · exact ih (i + 1) (by omega) later

theorem scanTrace_congr {base table : Address} {a b : Nat → Slot} {bucket : BitVec 8}
    (i fuel : Nat) (bound : i + fuel ≤ slots) (same : ∀ j < slots, a j = b j) :
    scanTrace base table a bucket i fuel = scanTrace base table b bucket i fuel := by
  induction fuel generalizing i with
  | zero => rfl
  | succ fuel ih =>
    rw [scanTrace, scanTrace, ih (i + 1) (by omega)]
    unfold roundTrace
    have selected : scan a bucket i = scan b bucket i :=
      scan_congr (fun j h => congrArg (qualifies bucket) (same j (by omega)))
        (fun j h => congrArg Slot.added (same j (by omega)))
    have data := same i (by omega)
    unfold bodyTrace
    rw [data, selected]
    cases choice : scan b bucket i with
    | none => rfl
    | some j =>
      dsimp only
      rw [same j (Nat.lt_trans (scan_index choice) (by omega))]

theorem FramedReplay.stack_unchanged {base : Address} {s t : Cpu} {trace : List Observation}
    (run : FramedReplay base s trace t)
    (noReturn : ∀ a, Access.returnWord a ∉ trace.filterMap Prod.snd) :
    t.regs.rsp = s.regs.rsp := by
  induction run with
  | done => rfl
  | @next s mid t event tail _ _ _ stack _ ih =>
    have later (a : Address) : Access.returnWord a ∉ tail.filterMap Prod.snd := by
      intro found
      apply noReturn a
      exact List.mem_filterMap.mpr (by
        obtain ⟨event, hit, eq⟩ := List.mem_filterMap.mp found
        exact ⟨event, List.mem_cons_of_mem _ hit, eq⟩)
    apply (ih later).trans
    unfold StackEffect at stack
    split at stack
    · rename_i a eq
      exact False.elim (noReturn a (List.mem_filterMap.mpr ⟨event, List.mem_cons_self, eq⟩))
    · exact stack

theorem scanTrace_no_return (base table : Address) (data : Nat → Slot) (bucket : BitVec 8)
    (i fuel : Nat) (inside : i + fuel ≤ slots) (a : Address) :
    Access.returnWord a ∉ (scanTrace base table data bucket i fuel).filterMap Prod.snd := by
  intro found
  obtain ⟨_, _, marker | label | timestamp⟩ :=
    scanTrace_reads base table data bucket i fuel inside _ found
  all_goals cases ‹Access.returnWord a = _›

end Discv5.Model.NodeRemove.X86_64
