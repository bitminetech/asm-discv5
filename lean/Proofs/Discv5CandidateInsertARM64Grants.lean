import Proofs.Discv5CandidateInsertARM64Deterministic

namespace Discv5.CandidateInsert.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in saveTrace setupTrace)

def GrantedTrace (s : State) (trace : List Access) : Prop := ∀ event ∈ trace, Granted s event

theorem GrantedTrace.append {s : State} {left right : List Access}
    (a : GrantedTrace s left) (b : GrantedTrace s right) : GrantedTrace s (left ++ right) :=
  fun event member => (List.mem_append.mp member).elim (a event) (b event)

theorem GrantedTrace.cons {s : State} {e : Access} {trace : List Access}
    (first : Granted s e) (tail : GrantedTrace s trace) : GrantedTrace s (e :: trace) :=
  fun event member => (List.mem_cons.mp member).elim (fun same => same.symm ▸ first) (tail event)

theorem grant_caller_code {s : State} (entry : Entry s) (site : Site) :
    s.mem.canExec (sitePC s.pc site) 4 = true ∧
      ∀ i < 4, inCode s (sitePC s.pc site + BitVec.ofNat 64 i) := by
  refine ⟨(entry.callerImage site).2.1, ?_⟩
  intro i width
  refine ⟨callerCode s.pc, caller_in_code s.pc, ?_⟩
  rw [sitePC, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact offset_in (caller_valid entry) (by change 4*site.val + i < 292; have limit := site.isLt; omega)

theorem grant_event {s : State} (entry : Entry s) (site : Site) : Granted s (event s.pc site) := by
  obtain ⟨execute, code⟩ := grant_caller_code entry site
  exact ⟨execute, code, fun _ _ impossible => by contradiction, fun _ _ impossible => by contradiction⟩

theorem grant_read {s : State} (entry : Entry s) (site : Site) {a : Address} {width : Nat}
    (allowed : s.mem.canRead a width = true) (seen : ∀ i < width, readLoan s (a + BitVec.ofNat 64 i)) :
    Granted s (event s.pc site (some (a, width))) := by
  obtain ⟨execute, code⟩ := grant_caller_code entry site
  refine ⟨execute, code, ?_, fun _ _ impossible => by contradiction⟩
  intro _ _ equal
  cases equal
  exact ⟨allowed, seen⟩

theorem grant_write {s : State} (entry : Entry s) (site : Site) {a : Address} {width : Nat}
    (allowed : s.mem.canWrite a width = true) (seen : ∀ i < width, writableLoan s (a + BitVec.ofNat 64 i)) :
    Granted s ⟨sitePC s.pc site, none, some (a, width)⟩ := by
  obtain ⟨execute, code⟩ := grant_caller_code entry site
  refine ⟨execute, code, fun _ _ impossible => by contradiction, ?_⟩
  intro _ _ equal
  cases equal
  exact ⟨allowed, seen⟩

private theorem frame_span {s : State} (entry : Entry s) (off width : Nat) (fits : off+width ≤ 96) :
    ∀ i < width, (stack s).Contains ((frame s).base + BitVec.ofNat 64 off + BitVec.ofNat 64 i) := by
  intro i inside
  apply frame_within_stack entry
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact offset_in (frame_valid entry) (by change off+i < 96; omega)

private theorem frame_grant_write {s : State} (entry : Entry s) (off width : Nat) (fits : off+width ≤ 96) :
    s.mem.canWrite ((frame s).base + BitVec.ofNat 64 off) width = true :=
  frame_write entry [] fits

theorem grant_frame_write {s : State} (entry : Entry s) (site : Site) {off width : Nat} (fits : off+width ≤ 96) :
    Granted s ⟨sitePC s.pc site, none, some ((frame s).base + BitVec.ofNat 64 off, width)⟩ :=
  grant_write entry site (frame_grant_write entry off width fits) (fun i hi => Or.inl (frame_span entry off width fits i hi))

theorem grant_frame_read {s : State} (entry : Entry s) (site : Site) {off width : Nat} (fits : off+width ≤ 96) :
    Granted s (event s.pc site (some ((frame s).base + BitVec.ofNat 64 off, width))) :=
  grant_read entry site (stack_read entry fits) (fun i hi => Or.inr (Or.inr (frame_span entry off width fits i hi)))

private theorem saves_granted {s : State} (entry : Entry s) (n : Nat) (bound : n ≤ 5) :
    GrantedTrace s (saveTrace s n) := by
  induction n with
  | zero => simp only [saveTrace, GrantedTrace, List.not_mem_nil, false_implies, implies_true]
  | succ n ih =>
    unfold saveTrace
    apply (ih (by omega)).append
    intro event member
    rcases List.mem_singleton.mp member with rfl
    exact grant_frame_write entry ⟨n+2, by omega⟩ (off := 16*(n+1)) (width := 16) (by omega)

theorem prepare_grants {s : State} (entry : Entry s) : GrantedTrace s (prepareTrace s) := by
  have first : Granted s ⟨s.pc, none, some ((frame s).base, 16)⟩ := by
    have granted := grant_frame_write entry 0 (off := 0) (width := 16) (by decide)
    change Granted s ⟨s.pc + 0#64, none, some ((frame s).base + 0#64, 16)⟩ at granted
    simpa only [BitVec.add_zero] using granted
  have setup : GrantedTrace s (setupTrace s) :=
    (GrantedTrace.cons first (GrantedTrace.cons (grant_event entry 1) (by simp [GrantedTrace]))).append
      (saves_granted entry 5 (by decide))
  have scratch : Granted s (event s.pc 10 (some (scratch s + 8#64, 8))) := by
    apply grant_read entry 10 entry.scratchRead
    intro i bound
    exact Or.inl (Or.inl (offset_in (scratch_loan_valid entry) bound))
  exact setup.append (.cons (grant_event entry 7) (.cons (grant_event entry 8) (.cons (grant_event entry 9)
    (.cons scratch (.cons (grant_event entry 11) (.cons (grant_event entry 12)
      (.cons (grant_event entry 13) (by simp [GrantedTrace]))))))))

end Discv5.CandidateInsert.ARM64
