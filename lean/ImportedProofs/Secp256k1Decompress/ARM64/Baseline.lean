import ImportedProofs.Secp256k1Decompress.ARM64.PublicTrace
import ImportedProofs.Secp256k1Decompress.ARM64.Requirements

namespace Discv5.Imported.Secp256k1Decompress.ARM64

open Crypto.ARM64.Imported

theorem baseline_equal : Crypto.Baseline.Stateless.Equal specification.requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base call env
    obtain ⟨events, out, run, bound, result, _, access⟩ :=
      call.entry.scheduled_first_return call.inverseExponent call.continuation env 0
    rw [call.placement] at run
    refine ⟨out, events, run, bound, result, ?_⟩
    intro e member a h
    exact (List.mem_singleton.mp h).symm ▸ access e member
  · intro base a b envA envB same _
    obtain ⟨events, outA, outB, runA, runB, _, _⟩ :=
      WrapperPublic.scheduled_trace same a.entry b.entry a.inverseExponent b.inverseExponent
        a.continuation b.continuation envA envB 0 0
    rw [a.placement] at runA
    rw [b.placement] at runB
    exact ⟨outA, outB, events, events.length, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩
  · intro _ _ _ _ _ _ _ ran
    exact ran.1

end Discv5.Imported.Secp256k1Decompress.ARM64

namespace ARM64.crypto_secp256k1_decompress

theorem equal : Crypto.Baseline.Stateless.Equal requirements :=
  Discv5.Imported.Secp256k1Decompress.ARM64.baseline_equal

end ARM64.crypto_secp256k1_decompress
