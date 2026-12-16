import ImportedProofs.Discv5SendMessage.ARM64DrawSites

namespace Discv5.SendMessage.ARM64
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : State} {j : Nat} {code : Address → Prop}

open Discv5.Random.ARM64

variable {d : DrawSite} {base : Address} {next : Site} {child t : State} {start : Word}

structure Resumed (l : Layout) (s t : State) (base : Address) (next : Site) : Prop where
  pc : t.pc = sitePC base next
  running : t.status = .Running
  live : Live t l
  slot : t.readReg64 (.gpr 21) = s.readReg64 (.gpr 21)
  probe : t.readReg64 (.gpr 24) = s.readReg64 (.gpr 24)

theorem resume_draw (call : DrawCall s child l d base next code)
    (abi : (t.pc = child.readReg64 .lr ∧ Crypto.ARM64.Imported.ModeledCPUABI child t ∧ t.status = .Running)) : Resumed l s t base next := by
  have reg := congrFun abi.2.1.nonvolatile
  exact ⟨abi.1.trans call.link,abi.2.2,⟨(reg 10).trans call.work,(reg 1).trans call.peer,
    (reg 2).trans call.endpoint,(reg 5).trans call.state,(reg 4).trans call.head,abi.2.1.stack.trans call.sp⟩,
    (reg 3).trans call.slot,(reg 6).trans call.probe⟩

theorem execute_draw {sha copy calls}
    (v : l.Valid i) (sep : CodeSeparate l code) (a : l.isa = .arm64)
    (generator : Generator s.mem l i start)
    (call : DrawCall s child l d base next code)
    (platform : DrawPlatform (childPC base .random) sha copy calls l code child) :
    (Random.ARM64.Entry (childPC base .random) sha copy calls child ∧
      PacketEncode.Delegation (SendMessage.scope l code) (Random.ARM64.scope (childPC base .random) sha copy child)) ∧
    ∃ t events, Completed (childPC base .random) sha copy calls child t events ∧
      (t.pc = child.readReg64 .lr ∧ Crypto.ARM64.Imported.ModeledCPUABI child t ∧ t.status = .Running) ∧ Resumed l s t base next ∧
      DrawEffect l i code s.mem t.mem d start ∧
      Preserved l code s.mem t.mem := by
  have keep := (call_stack v sep call.memory).1
  have gen := generator_preserved v generator keep.state
  have entry := draw_entry v sep a call.pc call.running call.arg call.sp
    call.dest platform
  obtain ⟨t,events,run,effect,abi⟩ :=
    invoke_draw (code := code) v a gen call.arg call.sp call.dest entry.1
  have combined := effect.prepend v call.memory
  exact ⟨entry,t,events,run,abi,resume_draw call abi,combined,combined.preserves v sep⟩

end Discv5.SendMessage.ARM64
