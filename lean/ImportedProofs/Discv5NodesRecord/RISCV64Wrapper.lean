import ImportedProofs.Discv5NodesRecord.RISCV64PairRuns

namespace Discv5.NodesRecord.RISCV64
open Discv5.Baseline
open LeanRV64D Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view stack Access OrdinaryWordWrite savedGpr)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.ENRDecode.RISCV64 (Lane LinkedImage Finished Trace decoderBound)
open Crypto.RISCV64 (CPU)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Discv5.OnAddNode (Target)

open Discv5.OnAddNode.RISCV64 (reader)
open Discv5.ENRDecode (decompressKey verifySignature)
open Discv5.NodeAdd.RISCV64 (endpointPlacement)

variable {l : Layout} {d : Descriptor l} {p : Placement} {base : Address} {s : Machine} {linked : LinkedImage} {u t : Machine} {r : ENRDecode.CheckedRecord} {q : Request}


open Discv5.Bucket.RISCV64 (stackPointer)
variable {e : Entry l p base s linked} {f : Entry l p base t linked} {w : Machine}

theorem wrapper_trace (e : Entry l p base s linked) (f : Entry l p base t linked)
    (q : Request) (history : History l) : history.wrapper s base q = history.wrapper t base q := by
  have sp := e.header.sp.trans f.header.sp.symm
  have slots (n : Nat) : Bucket.RISCV64.slotAddress s n = Bucket.RISCV64.slotAddress t n := by
    simp only [Bucket.RISCV64.slotAddress,stack,sp]
  have pushes (n : Nat) : spillTrace s base n = spillTrace t base n := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [spillTrace,ih,slots]
  have first : observed s base (siteAt 0) = observed t base (siteAt 0) := rfl
  have start : prefixTrace l s base = prefixTrace l t base := by rw [prefixTrace,prefixTrace,first,pushes]
  have last : exitTrace s base = exitTrace t base := by simp only [exitTrace,restoreTrace,slots]
  have advance (h : ForwardHistory) : h.wrapper l s base = h.wrapper l t base := by
    simp only [ForwardHistory.wrapper,last]
  have filter (r : ENRDecode.CheckedRecord) (h : FilterHistory) :
      h.wrapper l s base q r = h.wrapper l t base q r := by
    cases h <;> simp only [FilterHistory.wrapper,last,advance]
  cases history <;>
    simp only [History.wrapper,filter,arriveTrace,inspectTrace,start,last]

theorem PairedTrace.wrapper {ha hb : History l} (paired : PairedTrace e f ha hb)
    (same : SameInput e f) : History.wrapper s base e.request ha = History.wrapper t base f.request hb := by
  rw [same.request,wrapper_trace e f f.request ha]
  cases paired <;> rfl

end Discv5.NodesRecord.RISCV64
