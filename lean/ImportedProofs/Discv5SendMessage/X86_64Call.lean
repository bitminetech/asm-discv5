import ImportedProofs.Discv5SendMessage.X86_64Ready

namespace Discv5.SendMessage.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : Cpu} {j : Nat} {code : Address → Prop}

variable {r m : Arm64.Memory}

theorem encode_call {p calls g auth} {initial : Cpu}
    (v : l.Valid i) (sep : CodeSeparate l code)
    (input : Inputs r l i) (prep : Prepared l i r m) (route : DataSame l m (byteView s.mem))
    (args : Routed s l i)
    (entry : SaveEntry initial) (cur : Cursor initial 65 s)
    (image : ∀ q, (callerCode initial).Contains q → code q)
    (work : s.regs.r15 = l.scratch.base)
    (head : s.regs.r13 = l.header.base) (dst : s.regs.rbx = l.target.base)
    (sp : s.regs.rsp = (spillsArea l).base)
    (a : l.isa = .x86_64) (valid : canonical (childPC initial.rip .encode) = true)
    (access : ReadAccess (encodeStart initial.rip l s) l)
    (host : EncoderPlatform p calls g auth (encodeStart initial.rip l s) (l.encoder (selected i) 0) l.frame
      (packet i (material i)) (encoderLoan l code))
    (peer : PacketEncode.X86_64.Peer (PacketEncode.packetScope (l.encoder (selected i) 0) l.frame (encoderLoan l code))) (tick : Nat) :
    let child := encodeStart initial.rip l s
    Replay initial.rip (continuation initial) s
      (outputHeaderTrace initial.rip l.scratch.base ++ encodeTrace initial.rip s.regs.rsp) child ∧
      child.rip = childPC initial.rip .encode ∧ continuation child = sitePC initial.rip 74 ∧ child.regs.rsp = l.childSP ∧
      AtEncoder l i r (byteView child.mem) ∧
    PacketEncode.X86_64.Entry p calls g auth (l.encoder (selected i) 0) l.frame
      (packet i (material i)) (encoderLoan l code) child ∧
    ∃ tr t status,
      PacketEncode.X86_64.Execution p calls g auth (l.encoder (selected i) 0) l.frame
      (packet i (material i)) (encoderLoan l code) peer tick child tr t ∧
      PacketEncode.X86_64.Restored child t ∧ t.regs.rax = status ∧
      EncoderResult l i 0 (encoderLoan l code) (byteView child.mem) (byteView t.mem) status ∧
      Dispatch l i (byteView child.mem) (byteView t.mem) status ∧
      Preserved l code (byteView s.mem) (byteView t.mem) ∧
      t.rip = sitePC initial.rip 74 ∧ t.regs.rsp = (spillsArea l).base ∧ t.ms = none := by
  obtain ⟨path,target,ret,ptr,abi,atCall,kept⟩ :=
    prepare_encode v sep input prep route args entry cur image work head dst sp a valid
  have validEntry := encoder_entry v sep.text a ptr access abi atCall.header atCall.body host
  obtain ⟨tr,t,status,exec,restored,reg,result,dispatch⟩ :=
    invoke_encoder v atCall.queue atCall.body validEntry peer tick
  refine ⟨path,target,ret,ptr,atCall,validEntry,tr,t,status,exec,restored,reg,result,dispatch,
    kept.trans (encoder_preserves v result),?_,?_,restored.2.2.1⟩
  · exact restored.1.trans ret
  · rw [restored.2.1,ptr,← child_sp a]
    exact BitVec.sub_add_cancel _ _

end Discv5.SendMessage.X86_64
