import ImportedProofs.Secp256k1PublicKey.ARM64.PublicationResources
import ImportedProofs.Secp256k1PublicKey.ARM64.PreparedMul
import ImportedProofs.Secp256k1PublicKey.ARM64.OutcomePair

namespace Discv5.Imported.Secp256k1PublicKey.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.CallFrame (State)

set_option maxRecDepth 16000 in
noncomputable def PreparedEntry.successStages {base : Addr} {s : Arm64.State}
    (entry : EntryMemory base s) (h : PreparedEntry base s) (affine : AffinePool base s)
    (output : OutputResources base s) (valid : validScalar (scalarOf s)) : SuccessStages base s := by
  refine ⟨?_, ?_, ?_⟩
  · intro decision dispatched
    exact (h.site entry dispatched valid).grants
  · intro decision dispatched
    let site := runDecoded prepareMul decision
    have ready := h.site entry dispatched valid
    have resources := h.mulResources entry dispatched valid
    let inv := resources.invocation
    have cpu : inv.cpu = mulEntryView base site := rfl
    have input := mul_input entry h.preparation h.generatorPool h.available dispatched valid
    refine ⟨h.codeKept entry dispatched ready.effect .wrapper, inv, cpu, input.scalar inv cpu,
      input.point inv cpu, ?_⟩
    intro events restricted out calculated equality frame pc stack live
    exact h.affineResources entry affine dispatched valid cpu calculated equality frame pc stack live
  · intro decision dispatched
    dsimp only
    intro next events trace result _ out
    exact (h.finishResources entry output dispatched valid trace result out).admission

structure CallerResources (base : Addr) (scope : BorrowScope) (s : State) : Prop where
  rejection : RejectionAuthority base scope s
  prepared : PreparedEntry base s.cpu
  affine : AffinePool base s.cpu
  output : OutputResources base s.cpu

theorem callable {base : Addr} {s t : State} {scopeS scopeT : BorrowScope}
    (envS : BorrowEnvironment scopeS (fun _ => True)) (envT : BorrowEnvironment scopeT (fun _ => True))
    (left : CallerResources base scopeS s) (right : CallerResources base scopeT t)
    (same : DispatchPublic s.cpu t.cpu) (links : s.cpu.readReg64 .lr = t.cpu.readReg64 .lr)
    (pc : s.cpu.pc = base) (tickS tickT : Nat) :
    ∃ events outS outT answerS answerT,
      ScalarSchedule (base := base) envS tickS s events outS ∧
      ScalarSchedule (base := base) envT tickT t events outT ∧
      events.length ≤ Secp256k1PointMul.ARM64.instructionCount + 116752 ∧
      ScheduledOutcome scopeS s outS answerS ∧ ScheduledOutcome scopeT t outT answerT ∧
      (∀ e ∈ events, e.pc ≠ s.cpu.readReg64 .lr) ∧
      (∀ e ∈ events, CallAccess scopeS (observedAccessEvent e)) ∧
      (∀ e ∈ events, CallAccess scopeT (observedAccessEvent e)) := by
  exact outcome_pair_scheduled envS envT left.rejection right.rejection
    (left.prepared.successStages left.rejection.entry left.affine left.output)
    (right.prepared.successStages right.rejection.entry right.affine right.output)
    same links pc tickS tickT

end Discv5.Imported.Secp256k1PublicKey.ARM64
