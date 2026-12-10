import Proofs.Discv5SessionPutARM64InputSafety
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

/-- The saved-register frame is exclusive of the nested frame and slot stores. -/
structure ABISafety (base : Address) (s : State) : Prop where
  lookup : ∀ j < 12, ∀ k < 8, ¬(Discv5.SessionFind.ARM64.stack (findEntryProxy base s)).Contains ((Discv5.Bucket.ARM64.stack s).base+BitVec.ofNat 64 (8*j)+BitVec.ofNat 64 k)
  copies : ∀ j < 12, ∀ k < 8, ¬Discv5.Copy.ARM64.Within (selectedAtEntry s) 64 ((Discv5.Bucket.ARM64.stack s).base+BitVec.ofNat 64 (8*j)+BitVec.ofNat 64 k)
  stores : ∀ j < 12, ∀ k < 8, ∀ off ∈ [64,72,80,88,96,104], ¬Discv5.Zero.ARM64.Within (selectedAtEntry s+BitVec.ofNat 64 off) 8 ((Discv5.Bucket.ARM64.stack s).base+BitVec.ofNat 64 (8*j)+BitVec.ofNat 64 k)
end Discv5.SessionPut.ARM64
