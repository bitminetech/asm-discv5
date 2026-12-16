import ImportedProofs.Discv5NodesRecord.X86_64PairRuns

namespace Discv5.NodesRecord.X86_64
open Discv5.Baseline
open X86
open Discv5.NodeAdd.X86_64 (Access continuation Grants Readable Writable Executable Nonvolatile)
open Crypto.X86_64 (platformState)
open Discv5.ENRDecode.X86_64 (LinkLayout Invocation SerialResult Observation instructionBudget)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Discv5.OnAddNode (Target)

open Discv5.OnAddNode.X86_64 (reader)
open Discv5.ENRDecode (decompressKey verifySignature)

variable {l : Layout} {d : Descriptor l} {s : Cpu} {mode : LinkLayout} {u t : Cpu} {r : ENRDecode.CheckedRecord} {q : Request}


open Discv5.NodeAdd.X86_64 (observe spillAddress)
variable {e : Entry l s mode} {f : Entry l t mode} {w : Cpu}

theorem wrapper_trace (e : Entry l s mode) (f : Entry l t mode) (pc : s.rip = t.rip)
    (q : Request) (history : History l) : history.wrapper s q = history.wrapper t q := by
  have sp := e.header.sp.trans f.header.sp.symm
  have first (u : Cpu) : observe (afterPush u 6) (instructionAt 6) = event u.rip 6 := rfl
  have start : prefixTrace l s = prefixTrace l t := by
    simp only [prefixTrace,prologueTrace,prologueEvent,guardTrace,first,spillAddress,sp,pc]
  have last : finishTrace s = finishTrace t := by
    simp only [finishTrace,popTrace,popEvent,spillAddress,sp,pc]
  have look (h : LookupHistory) : h.wrapper l s = h.wrapper l t := by
    cases h <;> simp only [LookupHistory.wrapper,pc]
  have advance (h : ForwardHistory) : h.wrapper l s = h.wrapper l t := by
    simp only [ForwardHistory.wrapper,last,pc,look]
  have filter (r : ENRDecode.CheckedRecord) (h : FilterHistory) :
      h.wrapper l s q r = h.wrapper l t q r := by
    cases h <;> simp only [FilterHistory.wrapper,last,advance,pc]
  cases history <;>
    simp only [History.wrapper,filter,arriveTrace,inspectTrace,start,last,pc,stack,sp]

theorem PairedTrace.wrapper {ha hb : History l} (paired : PairedTrace e f ha hb)
    (same : SameInput e f) : History.wrapper s e.request ha = History.wrapper t f.request hb := by
  rw [same.request,wrapper_trace e f same.pc f.request ha]
  cases paired <;> rfl

end Discv5.NodesRecord.X86_64
