import ImportedProofs.Discv5NodesRecord.ARM64Disclosure

namespace Discv5.NodesRecord.ARM64
open Discv5.Baseline
open Arm64 Crypto.ARM64.Imported
open Discv5.Bucket.ARM64 (Access continuation)
open Discv5.ENRDecode.ARM64 (Invocation ScheduledResult instructionCeiling)
open Discv5.Hash.ARM64 (stationary)

/-- A single NODES descriptor is processed under the owner's grants.
    The lookup state remains private. Routing decisions and successfully
    appended FOUND records are observable. -/
def requirements : Requirements where
  image := arm64Image Image.arm64
  reference := ∀ l s images (e : Entry l s images), Interface e →
    ∀ history t, Run e history t → Matches e history t
  abi := ∀ l s images (e : Entry l s images), Interface e →
    ∀ history t, Run e history t → Returned e t
  memorySafety := Links ∧ (∀ l s images (e : Entry l s images), ∀ c : Interface e,
    ∀ history t, Run e history t → Protected c history)
  termination := ∀ l s images (e : Entry l s images), Interface e →
    (∃ history t, Run e history t) ∧
    ∀ history t, Run e history t →
      (History.wrapper s e.request history).length + history.nested ≤ stepLimit instructionCeiling
  concurrency := ∀ l s images (e : Entry l s images), Interface e →
    ∀ history t, Run e history t → RaceFree e history ∧ PeerFrame l s t
  publicTrace := ∀ l s t images (e : Entry l s images) (f : Entry l t images),
    Interface e → Interface f → SameInput e f →
    (∀ ha hb u w, Run e ha u → Run f hb w →
      PairedTrace e f ha hb ∧ History.wrapper s e.request ha = History.wrapper t f.request hb) ∧
    ∃ history u w, Run e history u ∧ Run f history w ∧
      History.wrapper s e.request history = History.wrapper t f.request history
  disclosure := ∀ l s t images (e : Entry l s images) (f : Entry l t images),
    Interface e → Interface f → SameInput e f →
    ∀ ha hb u w, Run e ha u → Run f hb w → disclosed e = disclosed f
  timing := ∀ l s t images (e : Entry l s images) (f : Entry l t images),
    Interface e → Interface f → SameInput e f →
    ∀ cost : List Access → History l → Nat, ∃ ha hb u w, Run e ha u ∧ Run f hb w ∧
      cost (History.wrapper s e.request ha) ha = cost (History.wrapper t f.request hb) hb
  effects := LocalOnly ∧ (∀ l s images (e : Entry l s images), Interface e →
    ∀ history t, Run e history t → Accounted e t ∧ Outer l s t)

end Discv5.NodesRecord.ARM64
