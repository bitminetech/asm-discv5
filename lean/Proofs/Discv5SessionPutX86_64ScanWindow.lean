import Proofs.Discv5SessionPutX86_64StackEffects
namespace Discv5.SessionFind.X86_64
open X86 Discv5.Baseline
open Discv5.SessionPut.X86_64 (StackWindowEvent)
open Discv5.Bucket.X86_64 (spillAddress)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

def SafeData (low : Address) (d : DataRead) : Prop :=
  match d with
  | .inputByte _ => True
  | .returnWord p => p = low

theorem blend_window (base high low : Address) (apart : high ≠ low)
    (sites : List CalleeSite) (reads : List DataRead) (safe : ∀ d ∈ reads, SafeData low d) :
    ∀ e ∈ blend base sites reads, StackWindowEvent high low e := by
  induction sites generalizing reads with
  | nil => simp [blend]
  | cons site sites ih =>
    intro e member
    unfold blend at member
    split at member
    · cases reads with
      | nil =>
        simp only [List.head?_nil, List.tail_nil, Option.map_none, List.mem_cons] at member
        rcases member with rfl | member
        · simp [StackWindowEvent]
        · exact ih [] (by simp) e member
      | cons d rest =>
        simp only [List.head?_cons, List.tail_cons, Option.map_some, List.mem_cons] at member
        rcases member with rfl | member
        · have hd := safe d (List.mem_cons_self ..)
          cases d with
          | inputByte p => simp [StackWindowEvent, readAddress]
          | returnWord p =>
            change p = low at hd
            subst p
            simpa [StackWindowEvent, readAddress, apart, Ne.symm apart]
        · exact ih rest (fun x hx => safe x (List.mem_cons_of_mem _ hx)) e member
    · simp only [List.mem_cons] at member
      rcases member with rfl | member
      · simp [StackWindowEvent]
      · exact ih reads safe e member

theorem compare_window (base left right high low : Address) (apart : high ≠ low) :
    ∀ e ∈ compareEvents base left right low, StackWindowEvent high low e := by
  apply blend_window _ _ _ apart
  intro d member
  unfold Discv5.Model.ByteEqual.X86_64.expectedReads at member
  rcases List.mem_append.mp member with data | final
  · obtain ⟨i, bound, item⟩ := List.mem_flatMap.mp data
    simp only [List.mem_cons, List.not_mem_nil, or_false] at item
    rcases item with rfl | rfl <;> trivial
  · obtain rfl := List.mem_singleton.mp final
    rfl

theorem scan_stack_apart {a : Authority} {s : Cpu} (entry : Entry a s) :
    spillAddress s 7 ≠ spillAddress s 8 := by
  intro equal
  have h := congrArg BitVec.toNat equal
  rw [slot_nat entry (n := 7) (by omega), slot_nat entry (n := 8) (by omega)] at h
  have lower := entry.stackLower
  omega

theorem marker_stack_apart {a : Authority} {s : Cpu} (entry : Entry a s) {i : Nat} (bound : i < slotCount) :
    slotAddress (table s) i + 64#64 ≠ spillAddress s 7 := by
  have stack : (stack s).Contains (spillAddress s 7) := by
    simpa using (slot_inside entry (n := 7) (j := 0) (by omega) (by omega) (by omega))
  have table : (tableLoan s).Contains (slotAddress (table s) i + 64#64) := by
    simpa using (table_span entry (index := i) (off := 64) (width := 8) bound (by decide) 0 (by omega))
  intro equal
  exact (entry.stackSeparate _ stack).2.2.2.2.1 (equal ▸ table)

theorem id_window {a : Authority} {s : Cpu} (entry : Entry a s) (p : Address) :
    ∀ e ∈ idTrace s p, StackWindowEvent (spillAddress s 7) (spillAddress s 8) e := by
  intro e listed
  simp only [idTrace, List.cons_append, List.nil_append, List.mem_cons, List.mem_append,
    List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | member | rfl | rfl
  all_goals try simp [StackWindowEvent, event]
  exact compare_window s.rip (p + 0#64) (needle s) _ _ (scan_stack_apart entry) e member

theorem endpoint_window {a : Authority} {s : Cpu} (entry : Entry a s) (p : Address) :
    ∀ e ∈ endpointTrace s p, StackWindowEvent (spillAddress s 7) (spillAddress s 8) e := by
  intro e listed
  simp only [endpointTrace, List.cons_append, List.nil_append, List.mem_cons, List.mem_append,
    List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | member | rfl | rfl
  all_goals try simp [StackWindowEvent, event]
  exact compare_window s.rip (p + 32#64) (endpoint s) _ _ (scan_stack_apart entry) e member

theorem probe_window {a : Authority} {s : Cpu} (entry : Entry a s) {i : Nat} (bound : i < slotCount) :
    ∀ e ∈ probeTrace s i, StackWindowEvent (spillAddress s 7) (spillAddress s 8) e := by
  intro e listed
  unfold probeTrace at listed
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with (rfl | rfl) | later
  · simp [StackWindowEvent, readEvent, marker_stack_apart entry bound]
  · simp [StackWindowEvent, event]
  · split at later
    · simp only [List.mem_append] at later
      rcases later with id | ep
      · exact id_window entry _ e id
      · split at ep
        · exact endpoint_window entry _ e ep
        · simp at ep
    · simp at later

theorem scan_window {a : Authority} {s : Cpu} (entry : Entry a s) (index count : Nat)
    (bound : index + count ≤ slotCount) :
    ∀ e ∈ scanTrace s index count, StackWindowEvent (spillAddress s 7) (spillAddress s 8) e := by
  induction count generalizing index with
  | zero => simp [scanTrace, StackWindowEvent, event]
  | succ n ih =>
    intro e listed
    unfold scanTrace at listed
    simp only [List.mem_append] at listed
    rcases listed with probe | later
    · exact probe_window entry (by omega) e probe
    · split at later
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at later
        rcases later with rfl | rfl <;> simp [StackWindowEvent, event]
      · simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_append] at later
        rcases later with (rfl | rfl | rfl) | rest
        all_goals try simp [StackWindowEvent, event]
        exact ih (index + 1) (by omega) e rest

end Discv5.SessionFind.X86_64
