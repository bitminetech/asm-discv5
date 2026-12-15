import ImportedProofs.Discv5OnAddNode.X86_64Boundary

namespace Discv5.OnAddNode.X86_64
open Discv5.Baseline
open X86
open Discv5.NodeAdd.X86_64 (Access continuation Grants Readable Writable Executable Nonvolatile)
open Crypto.X86_64 (platformState)
open Discv5.ENRDecode.X86_64 (LinkLayout Invocation SerialResult Observation instructionBudget)

/-- The core event handler has no status or OS operations. Its sole public
    result is the routing decision on the authenticated event. The owner
    retains the state, workspace and private stack across the whole call. -/
def requirements : Requirements where
  image := Image.x86_64
  reference := ∀ l s mode (e : Entry l s mode), Interface e →
    ∀ history t, Run e history t → Matches e history t
  abi := ∀ l s mode (e : Entry l s mode), Interface e →
    ∀ history t, Run e history t → Returned s t
  memorySafety := Links ∧ (∀ l s mode (e : Entry l s mode), Interface e →
    ∀ history, Protected e history)
  termination := ∀ l s mode (e : Entry l s mode), Interface e →
    (∃ history t, Run e history t) ∧
    ∀ history t, Run e history t → history.steps l s ≤ Target.x86_64.stepLimit instructionBudget
  concurrency := ∀ l s mode (e : Entry l s mode), Interface e →
    ∀ history t, Run e history t → RaceFree l s history ∧ PeerFrame l s t
  publicTrace := ∀ l s t mode (e : Entry l s mode) (f : Entry l t mode),
    Interface e → Interface f → SameInput e f →
    (∀ ha hb u w, Run e ha u → Run f hb w →
      PairedTrace e f ha hb ∧ ha.wrapper l s = hb.wrapper l t) ∧
    ∃ history u w, Run e history u ∧ Run f history w ∧
      history.wrapper l s = history.wrapper l t
  disclosure := ∀ l s t mode (e : Entry l s mode) (f : Entry l t mode),
    Interface e → Interface f → SameInput e f →
    ∀ ha hb u w, Run e ha u → Run f hb w → decision l s = decision l t
  timing := ∀ l s t mode (e : Entry l s mode) (f : Entry l t mode),
    Interface e → Interface f → SameInput e f →
    ∀ cost : List Access → History → Nat, ∃ ha hb u w, Run e ha u ∧ Run f hb w ∧
      cost (ha.wrapper l s) ha = cost (hb.wrapper l t) hb
  effects := LocalOnly ∧ (∀ l s mode (e : Entry l s mode), Interface e →
    ∀ history t, Run e history t → Confined l s t)

end Discv5.OnAddNode.X86_64
