import ImportedProofs.Discv5ENRDecode.ARM64CryptoObservedReplay
import ImportedProofs.Discv5HashARM64.Fetch

namespace Discv5.ENRDecode.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Hash.ARM64 (ObservedSteps WrapperOperation CallWords)

set_option maxRecDepth 16384

private theorem wrapperClass {op : Instr} (allowed : WrapperOperation op) : ReplayClass op := by
  cases allowed with
  | permitted permit =>
      apply cryptoReplayClass
      simp [Crypto.Poly1305.ARM64.localInstruction, permit]
  | call => exact .call

private theorem wrapper_eval (base : BitVec 64) (words : CallWords) (op : Instr) (s : State) :
    (Discv5.Hash.ARM64.program base words).evalInst op s = replayExec op s := by
  change execInstWithSvc (evalSvc noSyscalls) op s = execInstWithSvc noSyscalls op s
  have same : evalSvc noSyscalls = noSyscalls := by
    funext state
    simp [evalSvc, noSyscalls, State.setStatus]
  rw [same]

private theorem wrapper_running {base : BitVec 64} {words : CallWords} {s out : State}
    {trace : List InstructionObservation} (path : ObservedSteps (Discv5.Hash.ARM64.program base words) s trace out)
    (finalLive : out.status = .Running) : s.status = .Running := by
  cases path <;> assumption

/-- Replay a fetched hash-wrapper phase with exactly its supplier observation
sequence and the original byte and permission state. -/
theorem replayHashWrapper {base : BitVec 64} {words : CallWords} {before final : State}
    {trace : List InstructionObservation}
    (path : ObservedSteps (Discv5.Hash.ARM64.program base words) before trace final)
    (finalLive : final.status = .Running) (paint : BitVec 64 → Bool) :
    ∀ (s : State) (known : BitVec 64 → Prop),
      before = s.setMem (eagerOn paint s.mem) →
      (∀ a, known a → s.mem.isLazyFree a = false) →
      ReplayReady paint known (trace.map observationAccesses) →
      ∃ result, ObservedSteps (Discv5.Hash.ARM64.program base words) s trace result ∧
        final = result.setMem (eagerOn paint result.mem) ∧
        (∀ a, result.mem.perm a = s.mem.perm a) ∧
        ∀ a, replayWritten known (trace.map observationAccesses) a → result.mem.isLazyFree a = false := by
  induction path with
  | nil ghost =>
    intro s known initial clean _
    subst ghost
    exact ⟨s, .nil s, rfl, fun _ => rfl, clean⟩
  | @step ghost final inst events allowed running fetched tail ih =>
    intro s known initial clean ready
    subst ghost
    have supported := wrapperClass allowed
    have reads := ready_instruction paint s known clean ready.1
    have next := eagerOn_exec paint s inst supported reads
    have obs := observed_setMem paint s next
    simp only [List.map_cons, obs] at ready ⊢
    have live := wrapper_running tail finalLive
    rw [wrapper_eval, next] at live
    have nextClean : ∀ a, Written known (observationAccesses (instructionObservation inst s)) a →
        (replayExec inst s).mem.isLazyFree a = false := by
      intro a available
      exact replayExec_eager_of_class s inst a supported live (available.imp (clean a) id)
    have eq : (Discv5.Hash.ARM64.program base words).evalInst inst (s.setMem (eagerOn paint s.mem)) =
        (replayExec inst s).setMem (eagerOn paint (replayExec inst s).mem) :=
      (wrapper_eval _ _ _ _).trans next
    obtain ⟨out, rest, same, perm, eager⟩ := ih finalLive (replayExec inst s) _ eq nextClean ready.2
    have actualFetch : (Discv5.Hash.ARM64.program base words).fetchMem s.mem s.pc = some inst := by
      change (Discv5.Hash.ARM64.program base words).fetchMem (eagerOn paint s.mem) s.pc = some inst at fetched
      rwa [eagerOn_fetchMem] at fetched
    have actualEval := wrapper_eval base words inst s
    exact ⟨out, .step allowed running actualFetch (actualEval.symm ▸ rest), same,
      fun a => (perm a).trans (replayExec_perm s inst a supported live), eager⟩

end Discv5.ENRDecode.ARM64
