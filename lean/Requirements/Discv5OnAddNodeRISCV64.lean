import ImportedProofs.Discv5OnAddNode.RISCV64Boundary

namespace Discv5.OnAddNode.RISCV64
open Discv5.Baseline
open LeanRV64D Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view Access OrdinaryWordWrite savedGpr)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.ENRDecode.RISCV64 (Lane LinkedImage Finished Trace decoderBound)
open Crypto.RISCV64 (CPU)

/-- The core event handler has no status or OS operations. Its sole public
    result is the routing decision on the authenticated event. The owner
    retains the state, workspace and private stack across the whole call. -/
def requirements : Requirements where
  image := Image.riscv64
  reference := ∀ l p base s linked (e : Entry l p base s linked), Interface e →
    ∀ history t, Run e history t → Matches e history t
  abi := ∀ l p base s linked (e : Entry l p base s linked), Interface e →
    ∀ history t, Run e history t → Returned p s t
  memorySafety := Links ∧ (∀ l p base s linked (e : Entry l p base s linked), Interface e →
    ∀ history, Protected e history)
  termination := ∀ l p base s linked (e : Entry l p base s linked), Interface e →
    (∃ history t, Run e history t) ∧
    ∀ history t, Run e history t → history.steps l s base ≤ Target.riscv64.stepLimit (decoderBound linked)
  concurrency := ∀ l p base s linked (e : Entry l p base s linked), Interface e →
    ∀ history t, Run e history t → RaceFree l s base history ∧ PeerFrame l p s t
  publicTrace := ∀ l p base s t linked (e : Entry l p base s linked) (f : Entry l p base t linked),
    Interface e → Interface f → SameInput e f →
    (∀ ha hb u w, Run e ha u → Run f hb w →
      PairedTrace e f ha hb ∧ ha.wrapper l s base = hb.wrapper l t base) ∧
    ∃ history u w, Run e history u ∧ Run f history w ∧
      history.wrapper l s base = history.wrapper l t base
  disclosure := ∀ l p base s t linked (e : Entry l p base s linked) (f : Entry l p base t linked),
    Interface e → Interface f → SameInput e f →
    ∀ ha hb u w, Run e ha u → Run f hb w → decision l p s = decision l p t
  timing := ∀ l p base s t linked (e : Entry l p base s linked) (f : Entry l p base t linked),
    Interface e → Interface f → SameInput e f →
    ∀ cost : List Access → History → Nat, ∃ ha hb u w, Run e ha u ∧ Run f hb w ∧
      cost (ha.wrapper l s base) ha = cost (hb.wrapper l t base) hb
  effects := LocalOnly ∧ (∀ l p base s linked (e : Entry l p base s linked), Interface e →
    ∀ history t, Run e history t → Confined l p s t)

end Discv5.OnAddNode.RISCV64
