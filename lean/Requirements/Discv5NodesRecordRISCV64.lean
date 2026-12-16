import ImportedProofs.Discv5NodesRecord.RISCV64Disclosure

namespace Discv5.NodesRecord.RISCV64
open Discv5.Baseline
open LeanRV64D Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view Access OrdinaryWordWrite savedGpr)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.ENRDecode.RISCV64 (Lane LinkedImage Finished Trace decoderBound)
open Crypto.RISCV64 (CPU)

/-- A single NODES descriptor is processed under the owner's grants.
    The lookup state remains private. Routing decisions and successfully
    appended FOUND records are observable. -/
def requirements : Requirements where
  image := Image.riscv64
  reference := ∀ l p base s linked (e : Entry l p base s linked), Interface e →
    ∀ history t, Run e history t → Matches e history t
  abi := ∀ l p base s linked (e : Entry l p base s linked), Interface e →
    ∀ history t, Run e history t → Returned e t
  memorySafety := Links ∧ (∀ l p base s linked (e : Entry l p base s linked), ∀ c : Interface e,
    ∀ history t, Run e history t → Protected c history)
  termination := ∀ l p base s linked (e : Entry l p base s linked), Interface e →
    (∃ history t, Run e history t) ∧
    ∀ history t, Run e history t →
      (History.wrapper s base e.request history).length + history.nested ≤ stepLimit (decoderBound linked)
  concurrency := ∀ l p base s linked (e : Entry l p base s linked), Interface e →
    ∀ history t, Run e history t → RaceFree e history ∧ PeerFrame l p s t
  publicTrace := ∀ l p base s t linked (e : Entry l p base s linked) (f : Entry l p base t linked),
    Interface e → Interface f → SameInput e f →
    (∀ ha hb u w, Run e ha u → Run f hb w →
      PairedTrace e f ha hb ∧ History.wrapper s base e.request ha = History.wrapper t base f.request hb) ∧
    ∃ history u w, Run e history u ∧ Run f history w ∧
      History.wrapper s base e.request history = History.wrapper t base f.request history
  disclosure := ∀ l p base s t linked (e : Entry l p base s linked) (f : Entry l p base t linked),
    Interface e → Interface f → SameInput e f →
    ∀ ha hb u w, Run e ha u → Run f hb w → disclosed e = disclosed f
  timing := ∀ l p base s t linked (e : Entry l p base s linked) (f : Entry l p base t linked),
    Interface e → Interface f → SameInput e f →
    ∀ cost : List Access → History l → Nat, ∃ ha hb u w, Run e ha u ∧ Run f hb w ∧
      cost (History.wrapper s base e.request ha) ha = cost (History.wrapper t base f.request hb) hb
  effects := LocalOnly ∧ (∀ l p base s linked (e : Entry l p base s linked), Interface e →
    ∀ history t, Run e history t → Accounted e t ∧ Outer l p s t)

end Discv5.NodesRecord.RISCV64
