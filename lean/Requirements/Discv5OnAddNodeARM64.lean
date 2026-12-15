import ImportedProofs.Discv5OnAddNode.ARM64Boundary

namespace Discv5.OnAddNode.ARM64
open Discv5.Baseline
open Arm64 Crypto.ARM64.Imported
open Discv5.Bucket.ARM64 (Access continuation)
open Discv5.ENRDecode.ARM64 (Invocation ScheduledResult instructionCeiling)
open Discv5.Hash.ARM64 (stationary)

/-- The core event handler has no status or OS operations. Its sole public
    result is the routing decision on the authenticated event. The owner
    retains the state, workspace and private stack across the whole call. -/
def requirements : Requirements where
  image := arm64Image Image.arm64
  reference := ∀ l s images (e : Entry l s images), Interface e →
    ∀ history t, Run e history t → Matches e history t
  abi := ∀ l s images (e : Entry l s images), Interface e →
    ∀ history t, Run e history t → Returned s t
  memorySafety := Links ∧ (∀ l s images (e : Entry l s images), Interface e →
    ∀ history, Protected e history)
  termination := ∀ l s images (e : Entry l s images), Interface e →
    (∃ history t, Run e history t) ∧
    ∀ history t, Run e history t → history.steps l s ≤ Target.arm64.stepLimit instructionCeiling
  concurrency := ∀ l s images (e : Entry l s images), Interface e →
    ∀ history t, Run e history t → RaceFree l s history ∧ PeerFrame l s t
  publicTrace := ∀ l s t images (e : Entry l s images) (f : Entry l t images),
    Interface e → Interface f → SameInput e f →
    (∀ ha hb u w, Run e ha u → Run f hb w →
      PairedTrace e f ha hb ∧ ha.wrapper l s = hb.wrapper l t) ∧
    ∃ history u w, Run e history u ∧ Run f history w ∧
      history.wrapper l s = history.wrapper l t
  disclosure := ∀ l s t images (e : Entry l s images) (f : Entry l t images),
    Interface e → Interface f → SameInput e f →
    ∀ ha hb u w, Run e ha u → Run f hb w → decision l s = decision l t
  timing := ∀ l s t images (e : Entry l s images) (f : Entry l t images),
    Interface e → Interface f → SameInput e f →
    ∀ cost : List Access → History → Nat, ∃ ha hb u w, Run e ha u ∧ Run f hb w ∧
      cost (ha.wrapper l s) ha = cost (hb.wrapper l t) hb
  effects := LocalOnly ∧ (∀ l s images (e : Entry l s images), Interface e →
    ∀ history t, Run e history t → Confined l s t)

end Discv5.OnAddNode.ARM64
