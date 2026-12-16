import ImportedProofs.Discv5SendMessage.ARM64Ready

namespace Discv5.SendMessage.ARM64
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : State} {j : Nat} {code : Address → Prop}

variable {r m : Arm64.Memory}

theorem encode_call {p calls} {initial : State}
    (v : l.Valid i) (sep : CodeSeparate l code)
    (input : Inputs r l i) (prep : Prepared l i r m) (route : DataSame l m s.mem)
    (args : Routed s l i)
    (entry : SaveEntry initial) (cur : Cursor initial 71 s)
    (image : ∀ q, (callerCode initial).Contains q → code q)
    (work : s.readReg64 (.gpr 28) = l.scratch.base)
    (head : s.readReg64 (.gpr 22) = l.header.base) (dst : s.readReg64 (.gpr 19) = l.target.base)
    (sp : s.sp = l.childSP)
    (grant : ∀ off : Nat, off+8 ≤ 24 → s.mem.canWrite (l.output.base+BitVec.ofNat 64 off) 8 = true)
    (a : l.isa = .arm64)
    (access : ReadAccess (encodeStart initial.pc l s) l)
    (host : EncoderPlatform p calls (encodeStart initial.pc l s) (l.encoder (selected i) 0) l.frame
      (packet i (material i)) (encoderLoan l code))
    (peer : PacketEncode.ARM64.Peer (PacketEncode.packetScope (l.encoder (selected i) 0) l.frame (encoderLoan l code))) (tick : Nat) :
    let child := encodeStart initial.pc l s
    Replay initial.pc (continuation initial) s
      (outputHeaderTrace initial.pc l.scratch.base ++ encodeTrace initial.pc) child ∧
      child.pc = childPC initial.pc .encode ∧ child.readReg64 .lr = sitePC initial.pc 81 ∧ child.sp = l.childSP ∧
      AtEncoder l i r child.mem ∧
    PacketEncode.ARM64.Entry p calls (l.encoder (selected i) 0) l.frame
      (packet i (material i)) (encoderLoan l code) child ∧
    ∃ tr t status,
      PacketEncode.ARM64.Execution p calls (l.encoder (selected i) 0) l.frame
      (packet i (material i)) (encoderLoan l code) peer tick child tr t ∧
      PacketEncode.ARM64.Restored child t ∧ t.readReg64 .x0 = status ∧
      EncoderResult l i 0 (encoderLoan l code) child.mem t.mem status ∧
      Dispatch l i child.mem t.mem status ∧
      Preserved l code s.mem t.mem ∧
      t.pc = sitePC initial.pc 81 ∧ t.sp = l.childSP ∧ t.status = .Running := by
  obtain ⟨path,target,ret,ptr,abi,atCall,kept⟩ :=
    prepare_encode v sep input prep route args entry cur image work head dst sp grant
  have validEntry := encoder_entry v sep.text a ptr access abi atCall.header atCall.body host
  obtain ⟨tr,t,status,exec,restored,reg,result,dispatch⟩ :=
    invoke_encoder v atCall.queue atCall.body validEntry peer tick
  refine ⟨path,target,ret,ptr,atCall,validEntry,tr,t,status,exec,restored,reg,result,dispatch,
    kept.trans (encoder_preserves v result),?_,restored.2.1.trans ptr,restored.2.2.1⟩
  exact restored.1.trans ret

end Discv5.SendMessage.ARM64
