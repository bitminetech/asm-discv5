import ImportedProofs.Discv5OnAddNode.ARM64History

namespace Discv5.OnAddNode.ARM64
open Discv5.Baseline
open Arm64 Crypto.ARM64.Imported
open Discv5.Bucket.ARM64 (Access continuation)
open Discv5.ENRDecode.ARM64 (Invocation ScheduledResult instructionCeiling)
open Discv5.Hash.ARM64 (stationary)
open Discv5.Bucket.ARM64 (stack setupTrace saveTrace)

set_option maxRecDepth 14000
set_option maxHeartbeats 1300000

variable {l : Layout} {s : State} {images : Binding} {t : State}
    {e : Entry l s images} {f : Entry l t images}

theorem wrapper_trace (e : Entry l s images) (f : Entry l t images) (pc : s.pc = t.pc)
    (history : History) : history.wrapper l s = history.wrapper l t := by
  have sp := e.header.sp.trans f.header.sp.symm
  have start : prefixTrace l s = prefixTrace l t := by
    simp only [prefixTrace,setupTrace,saveTrace,guardTrace,stack,sp,pc]
  have last : finishTrace s = finishTrace t := by
    simp only [finishTrace,restoreTrace,restoreAccess,privateSP,stack,sp,pc]
  cases history <;> simp only [History.wrapper,start,last,pc]

theorem copy_trace {ba bb : List Copy.ARM64.Observation} {ea eb : List InstructionObservation} {u w : State}
    (a : Front e ba ea u) (b : Front f bb eb w) (pc : s.pc = t.pc) : ba = bb := by
  have left := a.copySite
  have right := b.copySite
  have same : Copy.ARM64.PublicEq a.a b.a := by
    exact ⟨by rw [left.pc,right.pc,pc],left.dst.trans right.dst.symm,left.src.trans right.src.symm,
      congrArg BitVec.toNat (left.len.trans right.len.symm),left.sp.trans right.sp.symm,
      by unfold Copy.ARM64.continuation; rw [left.ret,right.ret,pc]⟩
  have trace := ARM64.discv5_copy.equal.publicTrace
  simp only [Copy.ARM64.requirements] at trace
  exact (trace _ _ _ _ _ _ a.copyEntry b.copyEntry same a.copied b.copied).1

end Discv5.OnAddNode.ARM64
