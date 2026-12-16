import ImportedProofs.Discv5PacketEncode.X86_64StartEncoding
import ImportedProofs.Discv5PacketEncode.X86_64ExitRun
import ImportedProofs.Discv5PacketEncode.X86_64PublishWire

namespace Discv5.PacketEncode.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (read_write_word writeN_outside offset_in)
open Discv5.Copy.X86_64 (Grants)

set_option maxHeartbeats 3400000
set_option maxRecDepth 26000

variable {base : Val} {p : Children} {calls : CallWords} {s : Cpu}

open Crypto.X86_64 (byteView)

variable {l : Layout} {i : Input} {g : Grants}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}

open Discv5.NodeAdd.X86_64 (continuation Nonvolatile)
variable {auth : Crypto.Baseline.Authority}

structure SuccessTrace where
  clear : List BlockTrace
  plain : BlockTrace
  wire : PublicationTrace
  exit : LocalTrace

def SuccessRun (p : Children) (calls : CallWords) (g : Grants) (auth : Crypto.Baseline.Authority)
    (l : Layout) (f : Discv5.PacketEncode.Frame) (i : Input) (a : Authdata)
    (text : Address → Prop) (peer : Peer (packetScope l f text)) (tick : Nat)
    (s : Cpu) (tr : SuccessTrace) (out : Cpu) : Prop :=
  let t := checkedState l s i
  Path s.rip s (checkTrace l s i) t ∧
  ∃ mid u target,
    HeaderRun (HeaderBlock s.rip p calls g l f i a text) (headerOrder i.flag) t tr.clear mid ∧
    SupplyBlock s.rip p calls g l f i a .plain mid tr.plain u ∧
    PublicationRun s.rip p calls g auth l f i a text peer tick u tr.wire target ∧
    SuccessExit p calls f s target tr.exit out

theorem success_run (copy : Equal Copy.X86_64.requirements)
    (store : Equal StoreBE.X86_64.requirements)
    (w : Workspace l f i text)
    (arch : f.isa = .x86_64) (ptr : f.sp = s.regs.rsp)
    (entry : SaveEntry p calls s)
    (data : GuardInputs s i.flag.toBitVec l.recordCount
      (BitVec.ofNat 64 i.message.size) (BitVec.ofNat 64 l.packet.bytes))
    {h n : Nat} (choice : l.statusChoice i = .write h n)
    (abi : s.regs.rdi = l.head ∧ s.regs.rsi = l.dest ∧ s.regs.rdx = l.key ∧
      s.regs.rcx = l.message.base ∧ s.regs.r8 = l.packet.base)
    (input : Arguments (byteView s.mem) l i)
    (host : HeaderHost s.rip p g l f text (checkedState l s i))
    (cipher : CipherHost p auth l f text (checkedState l s i))
    (canon : canonical (continuation s) = true)
    (peer : Peer (packetScope l f text)) (tick : Nat) :
    ∃ a tr out, prepare i = .ok a ∧ h = (clear i a).size ∧ n = (resultBytes i a).size ∧
      l.expected i = .ok ⟨clear i a,resultBytes i a⟩ ∧
      SuccessRun p calls g auth l f i a text peer tick s tr out ∧
      StackChanges l f text (byteView s.mem) (byteView (checkedState l s i).mem) ∧
      out.rip = continuation s ∧ out.regs.rsp = s.regs.rsp + 8#64 ∧ out.ms = none ∧
      out.regs.rax = 0#64 ∧ Nonvolatile s out ∧
      fixedRegs out = fixedRegs s ∧
      Outputs (byteView out.mem) l i a ∧
      ReturnFrame l f text (byteView (checkedState l s i).mem) (byteView out.mem) := by
  obtain ⟨guard,stable,_,a,ok,s₁,s₂,reference,_,blocks,mid,plain,u,header,
      first,ambient,frame,initial,ready⟩ :=
    start_encoding copy store w arch ptr entry data choice abi input host
  have current := cipher.initial.advance frame.toReturnFrame
  obtain ⟨wire,target,published,last,returned,kept,outputs,platformWire⟩ :=
    publish_wire copy w arch (buffer_sizes w.valid ok) entry.relocations data.canon cipher current peer tick initial ready
  have protectedFrame := frame.toReturnFrame.join kept
  obtain ⟨ops,out,ending,pc,sp,live,_,zero,regs,finishKept,final,preserved⟩ :=
    return_success w arch ptr entry (data.canon _) canon last
      protectedFrame outputs
  exact ⟨a,⟨blocks,plain,wire,ops⟩,out,ok,s₁,s₂,reference,
    ⟨guard,mid,u,target,header,first,published,ending⟩,
    stable,pc,sp,live,zero,regs,
    finishKept.fixed.trans (platformWire.trans (ambient.fixed.trans checked_fixed)),final,preserved⟩

end Discv5.PacketEncode.X86_64
