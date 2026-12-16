import ImportedProofs.Discv5NodesRecord.ARM64PairRuns

namespace Discv5.NodesRecord.ARM64
open Discv5.Baseline
open Arm64 Crypto.ARM64.Imported
open Discv5.Bucket.ARM64 (Access continuation)
open Discv5.ENRDecode.ARM64 (Invocation ScheduledResult instructionCeiling)
open Discv5.Hash.ARM64 (stationary)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Discv5.OnAddNode (Target)

open Discv5.OnAddNode.ARM64 (reader)
open Discv5.ENRDecode (decompressKey verifySignature)

variable {l : Layout} {d : Descriptor l} {s : State} {images : Binding} {u t : State} {r : ENRDecode.CheckedRecord} {q : Request}


open Discv5.Bucket.ARM64 (stack setupTrace saveTrace)
variable {e : Entry l s images} {f : Entry l t images} {w : State}

theorem wrapper_trace (e : Entry l s images) (f : Entry l t images) (pc : s.pc = t.pc)
    (q : Request) (history : History l) : history.wrapper s q = history.wrapper t q := by
  have sp := e.header.sp.trans f.header.sp.symm
  have start : prefixTrace l s = prefixTrace l t := by
    simp only [prefixTrace,setupTrace,saveTrace,guardTrace,stack,sp,pc]
  have last : finishTrace s = finishTrace t := by
    simp only [finishTrace,restoreTrace,restoreAccess,privateSP,stack,sp,pc]
  have look (h : LookupHistory) : h.wrapper l s = h.wrapper l t := by
    cases h <;> simp only [LookupHistory.wrapper,pc]
  have advance (h : ForwardHistory) : h.wrapper l s = h.wrapper l t := by
    simp only [ForwardHistory.wrapper,last,pc,look]
  have filter (r : ENRDecode.CheckedRecord) (h : FilterHistory) :
      h.wrapper l s q r = h.wrapper l t q r := by
    cases h <;> simp only [FilterHistory.wrapper,last,advance,pc]
  cases history <;>
    simp only [History.wrapper,filter,arriveTrace,inspectTrace,start,last,pc]

theorem PairedTrace.wrapper {ha hb : History l} (paired : PairedTrace e f ha hb)
    (same : SameInput e f) : History.wrapper s e.request ha = History.wrapper t f.request hb := by
  rw [same.request,wrapper_trace e f same.pc f.request ha]
  cases paired <;> rfl

end Discv5.NodesRecord.ARM64
