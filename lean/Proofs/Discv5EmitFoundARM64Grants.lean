import Proofs.Discv5EmitFoundARM64Safety
import Proofs.Discv5EmitFoundARM64Shape
import Proofs.Discv5ENREndpointARM64Steps

namespace Discv5.EmitFound.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in)
open Discv5.Action.ARM64 (write_permission)
open Discv5.ENREndpoint.ARM64 (within_region canRead_same)

set_option maxRecDepth 5000
set_option maxHeartbeats 900000

private theorem all_perms (m : Memory) (test : Option Perm → Bool) (a : Address) (w : Nat)
    (pointwise : ∀ i < w, m.allPerm test (a + BitVec.ofNat 64 i) 1 = true) :
    m.allPerm test a w = true := by
  induction w generalizing a with
  | zero => rfl
  | succ w ih =>
    have h := pointwise 0 (by omega)
    simp only [BitVec.add_zero, Memory.allPerm, Bool.and_true] at h
    rw [Memory.allPerm, Bool.and_eq_true_iff]
    refine ⟨h, ih _ ?_⟩
    intro i hi
    rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
    exact pointwise (1 + i) (by omega)

theorem copy_trace_grant {actual : Nat} {s c t : State} {source : Region} {offset : Nat} {resume : Site}
    {events : List Discv5.Copy.ARM64.Observation} (copy : CheckedCopy) (entry : Entry actual s)
    (fits : Fits s) (boundary : Boundary s c.mem) (spec : CopySpec s c source offset resume)
    (which : source = input s ∨ source = idLoan s)
    (copied : Discv5.Copy.ARM64.Completed c t events) :
    ∀ e ∈ events, span (copyCode s) e.pc 4 ∧ s.mem.canExec e.pc 4 = true ∧
      (∀ a w, e.read = some (a,w) → (span (input s) a w ∨ span (idLoan s) a w) ∧ s.mem.canRead a w = true) ∧
      (∀ a w, e.write = some (a,w) → span (actionBytes s) a w ∧ s.mem.canWrite a w = true) := by
  intro e hit
  have g := (copy.memorySafety c t events (call_copy_entry entry boundary fits spec) copied).1 e hit
  have exec (a : Address) : c.mem.canExec a 1 = s.mem.canExec a 1 := write_permission _ _ _ _ boundary.perms
  have writable (a : Address) : c.mem.canWrite a 1 = s.mem.canWrite a 1 := write_permission _ _ _ _ boundary.perms
  refine ⟨?_, all_perms _ _ _ _ (fun i hi => (exec _).symm.trans (g.2.1 i hi).2), ?_, ?_⟩
  · intro i hi
    have h := (g.2.1 i hi).1
    rw [spec.start] at h
    exact within_region _ (entry.codeValid (copyCode s) (by simp [imageRegions])) h
  · intro a width edge
    have region (i : Nat) (hi : i < width) : source.Contains (a + BitVec.ofNat 64 i) := by
      have h := (g.2.2.1 a width edge i hi).1
      change Discv5.Copy.ARM64.Within (Discv5.Copy.ARM64.source c) (Discv5.Copy.ARM64.size c) _ at h
      rw [spec.src, spec.size] at h
      exact within_region _ spec.sourceValid h
    refine ⟨which.elim (fun same => .inl (same ▸ region)) (fun same => .inr (same ▸ region)),
      Discv5.Bucket.ARM64.read_from_byte_grants _ _ _ (fun i hi => ?_)⟩
    have permission := (g.2.2.1 a width edge i hi).2
    have same := canRead_same (a + BitVec.ofNat 64 i) 1 (fun j hj => by
      have : j = 0 := by omega
      subst j
      simpa only [BitVec.add_zero] using boundary.inputCells entry spec.sourceLoan (region i hi))
    exact same.symm.trans permission
  · intro a width edge
    refine ⟨?_, all_perms _ _ _ _ (fun i hi => (writable _).symm.trans (g.2.2.2 a width edge i hi).2)⟩
    intro i hi
    exact copy_destination_inside entry fits spec (g.2.2.2 a width edge i hi).1

theorem memory_grants (action : CheckedAction) (copy : CheckedCopy) : requirements.memorySafety := by
  intro actual s t trace entry executed
  obtain ⟨pre, post, ⟨after, acted⟩, branch⟩ := complete_shape action copy entry executed
  obtain ⟨v, canonical, complete, _, _, _, _, _, _, perms, _⟩ := run action copy entry
  obtain ⟨rfl, _⟩ := completed_unique action copy entry executed complete
  let u := actionEntryState s
  have actionGrants := action.memorySafety actual u after trace.action (action_caller entry) acted
  obtain ⟨scratch, buffer, capacity, _⟩ := action_reads entry
  have sameLoan : Discv5.Action.ARM64.loan u = Discv5.Action.ARM64.loan s := by
    unfold Discv5.Action.ARM64.loan
    rw [buffer, capacity]
  have sameScratch : Discv5.Action.ARM64.scratchLoan u = Discv5.Action.ARM64.scratchLoan s := by
    unfold Discv5.Action.ARM64.scratchLoan
    rw [scratch]
  have sameStack : Discv5.Action.ARM64.frame u = actionStack s := by
    change Region.mk (s.sp - 96#64 - 96#64) 96 = Region.mk (s.sp - 192#64) 96
    rw [BitVec.sub_sub]
    rfl
  have actionPerms : ∀ a, u.mem.perm a = s.mem.perm a := by
    intro a
    change (actionEntryState s).mem.perm a = _
    rw [action_memory]
    exact Discv5.Copy.ARM64.writeBytes_perm _ _ _ _
  refine ⟨?_, ?_, ?_, ?_, perms⟩
  · intro e hit
    simp only [Transcript.body, List.mem_append, pre, post] at hit
    rcases hit with ((before | payload) | recordBatch) | ending
    · exact enter_granted entry e before
    · by_cases fits : Fits s
      · rw [if_pos fits] at branch
        obtain ⟨m, _, _, eq, _, ready, _⟩ := branch
        rw [eq] at payload
        exact payload_granted entry fits ready.output e payload
      · rw [if_neg fits] at branch
        rw [branch.1, List.mem_singleton] at payload
        rw [payload]
        exact plain_grant entry 15
    · by_cases fits : Fits s
      · rw [if_pos fits] at branch
        obtain ⟨_, _, _, _, eq, _⟩ := branch
        rw [eq] at recordBatch
        exact record_granted entry e recordBatch
      · rw [if_neg fits] at branch
        rw [branch.2.2.1] at recordBatch
        contradiction
    · exact finish_granted entry e ending
  · intro e hit
    have g := actionGrants.1 e hit
    refine ⟨?_, g.2.1, ?_, ?_⟩
    · unfold Memory.canExec at *
      rw [← write_permission _ _ _ _ actionPerms]
      exact g.1
    · intro a width h
      have grants := g.2.2.1 a width h
      change span (Discv5.Action.ARM64.scratchLoan u) a width ∨ span (Discv5.Action.ARM64.loan u) a width ∨
        span (Discv5.Action.ARM64.frame u) a width at grants
      rw [sameScratch, sameLoan, sameStack] at grants
      exact grants.elim (fun x => .inr (.inl x)) (fun h => h.elim (fun x => .inr (.inr x)) (fun x => .inl x))
    · intro a width h
      have grants := g.2.2.2 a width h
      change u.mem.canWrite a width = true ∧
        (span (Discv5.Action.ARM64.loan u) a width ∨ span (Discv5.Action.ARM64.frame u) a width) at grants
      rw [sameLoan, sameStack] at grants
      constructor
      · unfold Memory.canWrite at *
        rw [← write_permission _ _ _ _ actionPerms]
        exact grants.1
      · exact grants.2.elim Or.inr Or.inl
  · intro e hit
    have g := actionGrants.2.1 e hit
    refine ⟨?_, g.2.1, ?_⟩
    · unfold Memory.canExec
      rw [← write_permission _ _ _ _ actionPerms]
      exact g.1
    · intro a width h
      have grants := g.2.2 a width h
      change u.mem.canWrite a width = true ∧ span (Discv5.Action.ARM64.loan u) a width at grants
      rw [sameLoan] at grants
      refine ⟨?_, grants.2⟩
      unfold Memory.canWrite at *
      rw [← write_permission _ _ _ _ actionPerms]
      exact grants.1
  · intro e hit
    by_cases fits : Fits s
    · rw [if_pos fits] at branch
      obtain ⟨m, w, t, _, _, first, second, idDone, recDone⟩ := branch
      rw [List.mem_append] at hit
      exact hit.elim
        (copy_trace_grant copy entry fits first.boundary first.spec (.inr rfl) idDone e)
        (copy_trace_grant copy entry fits second.boundary second.spec (.inl rfl) recDone e)
    · rw [if_neg fits] at branch
      rw [branch.2.1, branch.2.2.2] at hit
      contradiction

end Discv5.EmitFound.ARM64
