import Proofs.Discv5EntrySetX86_64FullRun

namespace Discv5.EntrySet.X86_64
open X86 Discv5.Baseline

def NoWrite : Event → Prop
  | .caller event => event.write = none
  | .copy _ => False

theorem key_retirement_no_write (base leftBase rightBase : Address)
    (left right : List UInt8) (i n : Nat) :
    ∀ e ∈ keyRetirement base leftBase rightBase left right i n, NoWrite e := by
  induction n generalizing i with
  | zero => simp only [keyRetirement]; split <;> simp [NoWrite,marked]
  | succ n ih =>
    simp only [keyRetirement]
    split <;> split <;> simp_all [NoWrite,marked]
    exact ih (i+1)

theorem scan_retirement_no_write (s : Cpu) (key : List UInt8) (i : Nat)
    (entries : List Discv5.EntrySet.Entry) :
    ∀ e ∈ scanRetirement s key i entries, NoWrite e := by
  induction entries generalizing i with
  | nil => simp [scanRetirement,NoWrite,marked]
  | cons head tail ih =>
    simp only [scanRetirement]
    split <;> simp_all [NoWrite,marked]
    · intro e member
      rcases member with keyMember | rfl | rfl | tailMember
      · exact key_retirement_no_write _ _ _ _ _ _ _ e keyMember
      · rfl
      · rfl
      · exact ih _ e tailMember
    · exact key_retirement_no_write _ _ _ _ _ _ _

def StackWrites (s : Cpu) : Event → Prop
  | .caller event => ∀ a n, event.write = some (a,n) → Span (stack s) a n
  | .copy _ => False

theorem no_write_is_stack_write (s : Cpu) {e : Event} (h : NoWrite e) : StackWrites s e := by
  cases e with
  | caller event =>
    intro a n write
    change event.write = none at h
    rw [h] at write
    contradiction
  | copy event => exact h

theorem restore_no_write (s : Cpu) (n : Nat) : ∀ e ∈ restoreTrace s n, NoWrite e := by
  induction n with
  | zero => simp [restoreTrace]
  | succ n ih =>
    simp only [restoreTrace,List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
    intro e member
    rcases member with old | rfl
    · exact ih e old
    · rfl

theorem finish_no_write (s : Cpu) : ∀ e ∈ finishTrace s, NoWrite e := by
  simp only [finishTrace,List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
  intro e member
  rcases member with (rfl | inRestore) | rfl
  · rfl
  · exact restore_no_write s 6 e inRestore
  · rfl

/-- Every architecturally observed write on the full-table path is private stack. -/
theorem full_writes_stack {g : Grants} {s : Cpu} (entry : Entry g s) :
    ∀ e ∈ fullEvents s, StackWrites s e := by
  intro e member
  simp only [fullEvents,entrySearchEvents,prologueEvents,List.mem_append] at member
  rcases member with (((((saved | reserved) | setup) | loaded) | scanned) | capacity) | finished
  · simp only [saveTrace,List.mem_map,List.mem_range] at saved
    obtain ⟨i,hi,rfl⟩ := saved
    intro a n eq
    cases eq
    intro j hj
    exact sp_saved entry hi hj
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at reserved
    rcases reserved with rfl
    exact no_write_is_stack_write s rfl
  · simp only [List.mem_map,List.mem_cons,List.not_mem_nil,or_false] at setup
    obtain ⟨i,_,rfl⟩ := setup
    exact no_write_is_stack_write s rfl
  · simp only [searchEvents,List.mem_cons,List.not_mem_nil,or_false] at loaded
    rcases loaded with rfl | rfl | rfl
    · exact no_write_is_stack_write s rfl
    · intro a n eq
      cases eq
      simpa using workspace_span entry (off:=0) (width:=8) (by decide)
    · exact no_write_is_stack_write s rfl
  · exact no_write_is_stack_write s (scan_retirement_no_write s _ _ _ e scanned)
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at capacity
    rcases capacity with rfl | rfl | rfl <;> exact no_write_is_stack_write s rfl
  · exact no_write_is_stack_write s (finish_no_write s e finished)

end Discv5.EntrySet.X86_64
