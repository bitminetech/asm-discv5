import ImportedProofs.Discv5ENRDecode.ARM64CryptoObservedReplay
import Proofs.Keccak256.ARM64Execution

namespace Discv5.ENRDecode.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Keccak256.ARM64 (Execution)
open Crypto.Poly1305.ARM64 (localInstruction)

set_option maxRecDepth 16384

private theorem keccak_class (op : Instr) (allowed : permittedInstruction op = true) : ReplayClass op :=
  cryptoReplayClass op (show localInstruction op = true by simp [localInstruction, allowed])

/-- Replay the exact checked Keccak execution while preserving observations and
allowing original stack bytes to become readable only as stores initialize them. -/
theorem replayKeccakPath {base : BitVec 64} {before final : State} {code : List Instr}
    {trace : List InstructionObservation} (path : Execution base before code trace final)
    (allowed : code.all permittedInstruction = true) (paint : BitVec 64 → Bool) :
    ∀ (s : State) (known : BitVec 64 → Prop),
      before = s.setMem (eagerOn paint s.mem) →
      (∀ a, known a → s.mem.isLazyFree a = false) →
      ReplayReady paint known (trace.map observationAccesses) →
      ∃ result, Execution base s code trace result ∧
        final = result.setMem (eagerOn paint result.mem) ∧
        (∀ a, result.mem.perm a = s.mem.perm a) ∧
        ∀ a, replayWritten known (trace.map observationAccesses) a → result.mem.isLazyFree a = false := by
  induction path with
  | nil ghost live =>
    intro s known initial clean _
    subst ghost
    exact ⟨s, .nil s live, rfl, fun _ => rfl, clean⟩
  | @step ghost final inst rest events running fetched tail ih =>
    intro s known initial clean ready
    subst ghost
    simp only [List.all_cons, Bool.and_eq_true] at allowed
    have supported := keccak_class inst allowed.1
    have reads := ready_instruction paint s known clean ready.1
    have next := eagerOn_exec paint s inst supported reads
    have obs := observed_setMem paint s next
    simp only [List.map_cons, obs] at ready ⊢
    have live : (replayExec inst (s.setMem (eagerOn paint s.mem))).status = .Running := by
      cases tail <;> assumption
    rw [next] at live
    have nextClean : ∀ a, Written known (observationAccesses (instructionObservation inst s)) a →
        (replayExec inst s).mem.isLazyFree a = false := by
      intro a available
      exact replayExec_eager_of_class s inst a supported live (available.imp (clean a) id)
    obtain ⟨out, rest, same, perm, eager⟩ := ih allowed.2 (replayExec inst s) _ next nextClean ready.2
    have actualFetch : (Crypto.Keccak256.ARM64.program base).fetchMem s.mem s.pc = some inst := by
      change (Crypto.Keccak256.ARM64.program base).fetchMem (eagerOn paint s.mem) s.pc = some inst at fetched
      rwa [eagerOn_fetchMem] at fetched
    exact ⟨out, .step running actualFetch rest, same,
      fun a => (perm a).trans (replayExec_perm s inst a supported live), eager⟩

end Discv5.ENRDecode.ARM64
