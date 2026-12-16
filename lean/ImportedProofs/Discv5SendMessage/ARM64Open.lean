import ImportedProofs.Discv5SendMessage.ARM64Call
import ImportedProofs.Discv5SendMessage.Opening

namespace Discv5.SendMessage.ARM64
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : State} {j : Nat} {code : Address → Prop}

open Discv5.Bucket.ARM64 (pushed stack saved_length savedBytes setupTrace)
open Discv5.Copy.ARM64 (writeBytes_allPerm)

structure Live (s : State) (l : Layout) : Prop where
  work : s.readReg64 (.gpr 28) = l.scratch.base
  peer : s.readReg64 (.gpr 19) = l.target.base
  endpoint : s.readReg64 (.gpr 20) = l.endpoint.base
  state : s.readReg64 (.gpr 23) = l.state
  head : s.readReg64 (.gpr 22) = l.header.base
  sp : s.sp = l.childSP

theorem save_data (entry : SaveEntry s)
    (v : l.Valid i) (a : l.isa = .arm64) (sp : l.sp = s.sp)
    (code : Address → Prop) (input : Inputs s.mem l i) :
    DataSame l s.mem (pushed s 6).mem ∧
    (pushed s 6).mem.read64 (l.scratch.base+8) = l.state := by
  have frame : Changes (scope l code).protected s.mem (pushed s 6).mem (localArea l).Contains := by
    unfold localArea Layout.own
    rw [a,sp]
    intro q _ away
    apply Crypto.ARM64.Imported.read8_of_cell
    exact stack_prefix_outside (bytes := savedBytes s 6) entry (by rw [saved_length]) away
  have data := after_saves v input frame
  exact data

end Discv5.SendMessage.ARM64
