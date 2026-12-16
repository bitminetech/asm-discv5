import ImportedProofs.Discv5SendMessage.ARM64Compare

namespace Discv5.SendMessage.ARM64
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : State} {j : Nat} {code : Address → Prop}


variable {k : Input} {c : Context l i code} {f : Context l k code} {initial other : State}
    {e e' : Event}

open Discv5.Bucket.ARM64 (saveTrace setupTrace stack)

theorem Comparable.wrapper (same : Comparable c f initial other) :
    labels initial.pc l initial i = labels other.pc l other k := by
  have eq := same.start
  have ptr := same.left.sp.symm.trans same.right.sp
  have enter : firstTrace initial l.scratch.base = firstTrace other l.scratch.base := by
    simp only [firstTrace,setupTrace,saveTrace,stack,ptr,eq]
  have out : returnTrace initial = returnTrace other := by
    simp only [returnTrace,finishTrace,restoreTrace,restoreAccess,privateSP,stack,ptr,eq]
  unfold labels frontLabels ivLabels queueLabels
  rw [enter,out,eq,same.choices.found,same.choices.size]

end Discv5.SendMessage.ARM64
