import ImportedProofs.Secp256k1Verify.ARM64.PublicCompletion
import ImportedProofs.Secp256k1Verify.ARM64.Requirements

namespace Discv5.Imported.Secp256k1Verify.ARM64

open Crypto.ARM64.Imported

theorem baseline_equal : Crypto.Baseline.Stateless.Equal specification.requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base call env
    obtain ⟨events, out, _, bound, result, first, access, scalar, _⟩ :=
      call.entry.firstReturn call.constants env 0 call.fpcr
    rw [call.placement] at scalar
    refine ⟨⟨out, call.fpcr⟩, events, ⟨scalar, result.continuation, first⟩, bound, ⟨result, rfl⟩, ?_⟩
    intro e member a h
    exact (List.mem_singleton.mp h).symm ▸ access e member
  · intro base a b envA envB same _
    obtain ⟨eventsA, outA, runA, _, resultA, firstA, _, scalarA, _⟩ :=
      a.entry.firstReturn a.constants envA 0 a.fpcr
    obtain ⟨eventsB, outB, runB, _, resultB, firstB, _, scalarB, _⟩ :=
      b.entry.firstReturn b.constants envB 0 b.fpcr
    have equal := same.scheduled_trace a.entry b.entry a.constants b.constants
      runA runB resultA.continuation resultB.continuation
    rw [a.placement] at scalarA
    rw [b.placement, ← equal] at scalarB
    rw [← equal] at firstB
    exact ⟨⟨outA, a.fpcr⟩, ⟨outB, b.fpcr⟩, eventsA, eventsA.length,
      ⟨⟨scalarA, resultA.continuation, firstA⟩, rfl⟩,
      ⟨⟨scalarB, resultB.continuation, firstB⟩, rfl⟩⟩
  · intro _ _ _ _ _ _ _ ran
    exact ran.1

end Discv5.Imported.Secp256k1Verify.ARM64

namespace ARM64.crypto_secp256k1_verify

theorem equal : Crypto.Baseline.Stateless.Equal requirements :=
  Discv5.Imported.Secp256k1Verify.ARM64.baseline_equal

end ARM64.crypto_secp256k1_verify
