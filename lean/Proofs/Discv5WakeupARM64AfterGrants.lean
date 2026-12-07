import Proofs.Discv5WakeupARM64Grants

namespace Discv5.Wakeup.ARM64

open Arm64 Discv5.Baseline
open Discv5.Action.ARM64 (sitePC group_span write_permission)
open Discv5.Bucket.ARM64 (Access)
open Discv5.Copy.ARM64 (writeBytes_perm)

private theorem stack_restore_granted {actual : Nat} {s : State} (entry : Entry actual s)
    (site : Site) (offset : Nat) (fit : offset + 16 ≤ 96) :
    Granted s ⟨sitePC s.pc site, some ((stack s).base + BitVec.ofNat 64 offset, 16), none⟩ := by
  apply grant entry site _ none ?_ (by simp)
  rintro _ _ ⟨⟩
  refine ⟨?_, .inl (group_span (stack_valid entry.frame) fit)⟩
  apply Discv5.Bucket.ARM64.read_from_byte_grants
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact entry.frame.stackRead _ (by omega)

private theorem restore_granted {actual : Nat} {s : State} (entry : Entry actual s)
    (n : Nat) (fit : n ≤ 5) :
    ∀ e ∈ restoreTrace s n, Granted s e := by
  induction n with
  | zero => simp [restoreTrace]
  | succ n ih =>
    intro e member
    simp only [restoreTrace, List.mem_append, List.mem_singleton] at member
    rcases member with prev | rfl
    · exact ih (by omega) e prev
    · unfold restoreEvent Discv5.Bucket.ARM64.slot
      rw [show 8 * (2 * (5-n)) = 16 * (5-n) by omega]
      exact stack_restore_granted entry _ _ (by omega)

private theorem finish_granted {actual : Nat} {s : State} (entry : Entry actual s) :
    ∀ e ∈ finishTrace s, Granted s e := by
  intro e member
  simp only [finishTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with restore | (rfl | rfl)
  · exact restore_granted entry 5 (by decide) _ restore
  · have base := stack_restore_granted entry 39 0 (by decide)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using base
  · exact grant_plain entry 40

theorem action_permissions {s a : State} (view : ActionView a (actionBoundary s)) :
    ∀ addr, a.mem.perm addr = s.mem.perm addr := by
  intro addr
  have same : a.mem = spilled s := view.mem.trans (pushed_memory s)
  rw [same, spilled]
  exact writeBytes_perm _ _ _ _

theorem after_granted {actual : Nat} {s a b : State} (entry : Entry actual s)
    (view : ActionView a (actionBoundary s)) (result : Discv5.Action.ARM64.Result a b)
    (perms : ∀ addr, b.mem.perm addr = a.mem.perm addr) :
    ∀ e ∈ payloadTrace s.pc b ++ finishTrace s, Granted s e := by
  intro e member
  rcases List.mem_append.mp member with payload | finish
  · unfold payloadTrace at payload
    rcases List.mem_append.mp payload with start | store
    · rw [List.mem_singleton] at start
      subst e
      exact grant_plain entry 32
    · split at store
      · simp at store
      · rename_i success
        rw [List.mem_singleton] at store
        subst e
        have granted := payload_grant view (view.entry entry.action) result perms success
        apply grant entry 33 none _ (by simp)
        rintro _ _ ⟨⟩
        refine ⟨?_, .inr granted.2⟩
        have eq : ∀ addr, s.mem.perm addr = b.mem.perm addr :=
          fun addr => (perms addr |>.trans (action_permissions view addr)).symm
        unfold Memory.canWrite
        rw [write_permission _ _ _ _ eq]
        exact granted.1
  · exact finish_granted entry e finish

end Discv5.Wakeup.ARM64
