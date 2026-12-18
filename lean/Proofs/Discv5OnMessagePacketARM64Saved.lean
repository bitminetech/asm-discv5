import Proofs.Discv5OnMessagePacketARM64Restore
import Proofs.Discv5BucketARM64Replay

namespace Discv5.OnMessagePacket.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (stack slot offset_in read64_same read_from_byte_grants)

set_option maxRecDepth 7500 in
theorem saved_after {s : State} {m : Memory} (entry : SaveEntry s)
    (loaded : ImageLoaded s.pc m)
    (same : ∀ a, (stack s).Contains a → m.cells a = (spilled s).cells a)
    (read : ∀ a, (stack s).Contains a → m.canRead a 1 = true) : SavedFrame s m := by
  have inside (k : Nat) (fit : k < 12) (j : Nat) (hj : j < 8) :
      (stack s).Contains (slot (privateSP s) k + BitVec.ofNat 64 j) := by
    rw [slot,BitVec.add_assoc,← BitVec.ofNat_add]
    exact offset_in (stack_valid entry) (by change 8*k+j < 96; omega)
  refine ⟨loaded, ?_, ?_⟩
  · intro k hk
    apply read64_same
    exact fun j hj => same _ (inside k hk j hj)
  · intro k hk
    apply read_from_byte_grants
    exact fun j hj => read _ (inside k hk j hj)

end Discv5.OnMessagePacket.ARM64
