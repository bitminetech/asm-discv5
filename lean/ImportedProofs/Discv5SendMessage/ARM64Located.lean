import ImportedProofs.Discv5SendMessage.ARM64Search

namespace Discv5.SendMessage.ARM64
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : State} {j : Nat} {code : Address → Prop}

open Discv5.SessionFind.ARM64
variable {base : Address} {child : State} {r : Arm64.Memory}

theorem execute_find (v : l.Valid i) (sep : CodeSeparate l code) (a : l.isa = .arm64)
    (input : Inputs r l i) (f : Front l i r s.mem)
    (call : FieldCall s child l .find base 27 code)
    (args : FindArgs child l)
    (host : FindHost l code child) :
    SessionFind.ARM64.Entry child ∧
    ∃ t trace, SessionFind.ARM64.Completed child t trace ∧
      trace.length ≤ 121113 ∧
      (∀ e ∈ trace, SessionFind.ARM64.Granted child e) ∧
      PacketEncode.ARM64.fixedRegs t = PacketEncode.ARM64.fixedRegs child ∧
      Resumed l s t base 27 ∧
      t.readReg64 .x0 = chosen l i ∧
      Front l i r t.mem ∧ Preserved l code s.mem t.mem := by
  obtain ⟨stable,kept⟩ := call_stack v sep call.memory
  have front := f.extend v stable
  have data := front.lookup v input
  have entry := find_entry v sep a call args data host
  obtain ⟨work,idReg,ep,_⟩ := find_shape v data args
  obtain ⟨t,trace,run,bound,value,abi,grants,frame⟩ := invoke_find data work idReg ep entry
  have ptr := call.sp
  have inside := find_stack v a ptr
  have effect : Changes (scope l code).protected child.mem t.mem l.frame.stack.Contains := by
    intro q _ outside
    exact Crypto.ARM64.Imported.read8_of_cell q (frame q (fun h => outside (inside q h)))
  obtain ⟨after,stay⟩ := call_stack v sep effect
  have platform : PacketEncode.ARM64.fixedRegs t = PacketEncode.ARM64.fixedRegs child := by
    have vectors := congrArg State.vregs abi.2.2.1
    have fpsr := congrArg State.fpsr abi.2.2.1
    have thread := congrArg State.tpidrEl0 abi.2.2.1
    exact Prod.ext vectors (Prod.ext fpsr (Prod.ext thread (abi.2.2.2 18 rfl)))
  refine ⟨entry,t,trace,run,bound,grants,platform,?_,value,front.extend v after,kept.trans stay⟩
  obtain ⟨pc,sp,_,reg⟩ := abi
  exact ⟨pc.trans call.link,run.2.2,⟨(reg 28 rfl).trans call.work,(reg 19 rfl).trans call.peer,
    (reg 20 rfl).trans call.endpoint,(reg 23 rfl).trans call.state,(reg 22 rfl).trans call.head,
    sp.trans call.sp⟩,(reg 21 rfl).trans call.slot,(reg 24 rfl).trans call.probe⟩

end Discv5.SendMessage.ARM64
