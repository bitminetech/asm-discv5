import ImportedProofs.Discv5NodesRecord.X86_64Disclosure

namespace Discv5.NodesRecord.X86_64
open Discv5.Baseline
open X86
open Discv5.NodeAdd.X86_64 (Access continuation Grants Readable Writable Executable Nonvolatile)
open Crypto.X86_64 (platformState)
open Discv5.ENRDecode.X86_64 (LinkLayout Invocation SerialResult Observation instructionBudget)

/-- A single NODES descriptor is processed under the owner's grants.
    The lookup state remains private. Routing decisions and successfully
    appended FOUND records are observable. -/
def requirements : Requirements where
  image := Image.x86_64
  reference := ∀ l s mode (e : Entry l s mode), Interface e →
    ∀ history t, Run e history t → Matches e history t
  abi := ∀ l s mode (e : Entry l s mode), Interface e →
    ∀ history t, Run e history t → Returned e t
  memorySafety := Links ∧ (∀ l s mode (e : Entry l s mode), ∀ c : Interface e,
    ∀ history t, Run e history t → Protected c history)
  termination := ∀ l s mode (e : Entry l s mode), Interface e →
    (∃ history t, Run e history t) ∧
    ∀ history t, Run e history t →
      (History.wrapper s e.request history).length + history.nested ≤ stepLimit instructionBudget
  concurrency := ∀ l s mode (e : Entry l s mode), Interface e →
    ∀ history t, Run e history t → RaceFree e history ∧ PeerFrame l s t
  publicTrace := ∀ l s t mode (e : Entry l s mode) (f : Entry l t mode),
    Interface e → Interface f → SameInput e f →
    (∀ ha hb u w, Run e ha u → Run f hb w →
      PairedTrace e f ha hb ∧ History.wrapper s e.request ha = History.wrapper t f.request hb) ∧
    ∃ history u w, Run e history u ∧ Run f history w ∧
      History.wrapper s e.request history = History.wrapper t f.request history
  disclosure := ∀ l s t mode (e : Entry l s mode) (f : Entry l t mode),
    Interface e → Interface f → SameInput e f →
    ∀ ha hb u w, Run e ha u → Run f hb w → disclosed e = disclosed f
  timing := ∀ l s t mode (e : Entry l s mode) (f : Entry l t mode),
    Interface e → Interface f → SameInput e f →
    ∀ cost : List Access → History l → Nat, ∃ ha hb u w, Run e ha u ∧ Run f hb w ∧
      cost (History.wrapper s e.request ha) ha = cost (History.wrapper t f.request hb) hb
  effects := LocalOnly ∧ (∀ l s mode (e : Entry l s mode), Interface e →
    ∀ history t, Run e history t → Accounted e t ∧ Outer l s t)

end Discv5.NodesRecord.X86_64
