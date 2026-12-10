import Proofs.Discv5ShellClockX86_64MacosGrants
namespace Discv5.ShellClock.X86_64.Macos
open X86 Discv5.Baseline
open Discv5.ShellNow.X86_64.MacOS (Grants Completion)
set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

theorem completed_saved {g : Grants} {ca ra : Val} {s t : Cpu} (entry : Entry g ca ra s)
    (c : Completion) (r : RandomCompletion) (checked : Equal Discv5.ShellNow.X86_64.MacOS.requirements)
    {trace : Transcript} (run : Completed s ca ra c r t trace) : Saved s t := by
  have saved := (completed_properties entry c r checked run).2.2.2.1
  intro reg allowed
  cases reg <;> simp_all [Discv5.Bucket.X86_64.spillRegister]
  all_goals first | exact saved 0 (by decide) | exact saved 1 (by decide) | exact saved 2 (by decide) | exact saved 3 (by decide) | exact saved 4 (by decide) | exact saved 5 (by decide)

theorem peer_concurrency {g : Grants} {ca ra : Val} {s t : Cpu} (entry : Entry g ca ra s)
    (c : Completion) (r : RandomCompletion) (checked : Equal Discv5.ShellNow.X86_64.MacOS.requirements)
    {trace : Transcript} (run : Completed s ca ra c r t trace) {a : Val} (peer : Peer s a) (b : BitVec 8) :
    ∃ after, Completed (patch s a b) ca ra c r after trace ∧ after.regs.rax = t.regs.rax ∧
      Saved t after ∧ Ambient t after ∧ Result s after c r ∧
      ∀ p, ¬(frame s.regs.rsp).Contains p → ¬(childFrame s.regs.rsp).Contains p →
        ¬(tick s).Contains p → after.mem.read p = (patch t a b).mem.read p := by
  have patchedEntry := patch_entry entry peer b
  obtain ⟨after, other, done, status, memory⟩ := peer_frame entry c r checked run peer b
  have same : PublicEq ca ra ca ra s (patch s a b) c c r r := by
    refine ⟨rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, Iff.rfl⟩
    exact (patch_continuation entry peer b).symm
  have traces := public_trace entry patchedEntry same checked run done
  subst other
  have oldSaved := completed_saved entry c r checked run
  have newSaved := completed_saved patchedEntry c r checked done
  have oldAmbient := completed_ambient entry c r checked run
  have newAmbient := completed_ambient patchedEntry c r checked done
  have result := (completed_properties patchedEntry c r checked done).1
  refine ⟨after, done, status, ?_, ?_, ?_, memory⟩
  · intro reg allowed
    exact (newSaved reg allowed).trans (oldSaved reg allowed).symm
  · exact ⟨newAmbient.1.trans oldAmbient.1.symm, newAmbient.2.1.trans oldAmbient.2.1.symm,
      newAmbient.2.2.1.trans oldAmbient.2.2.1.symm, newAmbient.2.2.2.trans oldAmbient.2.2.2.symm⟩
  · exact result
end Discv5.ShellClock.X86_64.Macos
