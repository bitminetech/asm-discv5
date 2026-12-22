import ImportedProofs.Secp256k1Sign.WhoSignEntryARM64

namespace Discv5.IDSign.ARM64.Embedded
open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (Authority CallAccess BorrowScope)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Discv5.Hash.ARM64 (ScheduledPath)
open Crypto.Secp256k1.Sign.ARM64 (Interleaved instructionBudget)
open Discv5.Imported.Secp256k1Sign.Supplier (status)
open Discv5.IDVerify.ARM64 (leave exit_effect)

set_option maxHeartbeats 3800000
set_option maxRecDepth 32000
attribute [local irreducible] IDSign.reference Crypto.Secp256k1.Sign.reference
open Crypto.HMACSHA256 (regionSlice_inside)

variable {scope : BorrowScope} {layout : LinkLayout} {s : State} {a : Authority} {env : BorrowEnvironment scope (fun _ => True)}
  {tick : Nat} {c : Nested false .linux (signAddress s.pc layout)}
  {prior actual out : State} {before middle : List InstructionObservation}

theorem Opened.finish {fpcr} (h : Opened layout s a fpcr env tick before prior actual c)
    (r : Host layout s a scope)
    (run : Scheduled c env (tick + before.length) actual middle out) :
    ∃ after final, Run layout s a env tick before middle after actual out final ∧
      Returned s final (out.readReg64 .x0) ∧
      (∀ q, scope.protected q → ¬(callScope layout s).exclusive q → final.mem.cells q = s.mem.cells q) ∧
      (∀ e ∈ after, CallAccess (callScope layout s) (observedAccessEvent e)) ∧
      Discv5.IDVerify.ARM64.FetchedTrace (program s.pc layout) out after (doneState (translate out)) := by
  obtain ⟨after,tail,bound,grants⟩ := suffix run r.embed h.call r.entry h.hash r.apart
  have done := returned run r.embed h.call r.entry h.hash
  obtain ⟨final,ret,cpu,mem⟩ := tail.scheduled_for (wrapper_eval _ _) done.live
    (fun e hit => r.embed.access (grants e hit)) env
    (tick + before.length + middle.length) out rfl (fun _ _ => rfl)
  refine ⟨after,final,⟨h.run, ?_,ret,?_,?_⟩,done.transfer r.entry cpu (fun q hit => mem q (r.embed.seen q hit)),?_,grants,tail⟩
  · rw [← h.authority]; exact run.1
  · rw [List.length_append,List.length_append]
    exact Nat.add_le_add (Nat.add_le_add h.bounded run.2.2.2.1) bound
  · intro e he
    simp only [List.mem_append] at he
    exact he.elim (fun member => member.elim (fun hit => r.embed.access (prefix_access (h.safe e hit)))
      (run.2.2.2.2 e)) (fun hit => r.embed.access (grants e hit))
  · have site := h.hash.site r.entry h.call.dispatches
    have frame := run.frame (h.call.saved_frame r.entry h.hash) (visible r.embed site)
    intro p seen off
    apply (mem p seen).symm.trans
    have outside : ¬ (stack s).Contains p := fun hit => off (.inl hit)
    unfold doneState
    rw [(exit_effect _ frame.access).memory,(status_effect out).2.2.1]
    refine (run.2.2.1 p seen ?_).trans (site.outside p outside)
    rintro (hit | hit)
    · rw [site.private_window] at hit
      exact outside (regionSlice_inside _ 0 2032 r.entry.stackGrant.valid
        (by change 0 + 2032 ≤ 2320; decide) p hit)
    · rw [site.output_eq] at hit
      exact off (.inr hit)

end Discv5.IDSign.ARM64.Embedded
