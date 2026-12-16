import ImportedProofs.Discv5PacketEncode.ARM64StartEncoding
import ImportedProofs.Discv5PacketEncode.ARM64ExitRun
import ImportedProofs.Discv5PacketEncode.ARM64PublishWire

namespace Discv5.PacketEncode.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (read32_agrees offset_in)

set_option maxHeartbeats 2200000
set_option maxRecDepth 26000

variable {base : Addr} {p : Children} {calls : CallWords} {s : State}

variable {l : Layout} {i : Input}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}

open Discv5.Bucket.ARM64 (continuation)

structure SuccessTrace where
  clear : List BlockTrace
  plain : BlockTrace
  wire : PublicationTrace
  exit : LocalTrace

def SuccessRun (p : Children) (calls : CallWords)
    (l : Layout) (f : Discv5.PacketEncode.Frame) (i : Input) (a : Authdata)
    (text : Address → Prop) (peer : Peer (packetScope l f text)) (tick : Nat)
    (s : State) (tr : SuccessTrace) (out : State) : Prop :=
  let t := checkedState l s i
  Path s.pc calls s (checkTrace p l s i) t ∧
  ∃ mid u target,
    HeaderRun (HeaderBlock s.pc p calls l f i a text) (headerOrder i.flag) t tr.clear mid ∧
    SupplyBlock s.pc p calls l f i a .plain mid tr.plain u ∧
    PublicationRun s.pc p calls l f i a text peer tick u tr.wire target ∧
    SuccessExit p calls f s target tr.exit out

theorem success_run (copy : Equal Copy.ARM64.requirements)
    (store : Equal StoreBE.ARM64.requirements)
    (w : Workspace l f i text)
    (arch : f.isa = .arm64) (ptr : f.sp = s.sp)
    (entry : SaveEntry p calls s)
    (data : GuardInputs s i.flag.toBitVec l.recordCount
      (BitVec.ofNat 64 i.message.size) (BitVec.ofNat 64 l.packet.bytes))
    {h n : Nat} (choice : l.statusChoice i = .write h n)
    (abi : s.readReg64 .x0 = l.head ∧ s.readReg64 .x1 = l.dest ∧ s.readReg64 .x2 = l.key ∧
      s.readReg64 .x3 = l.message.base ∧ s.readReg64 .x4 = l.packet.base)
    (input : Arguments s.mem l i)
    (host : HeaderHost s.pc p l f text (checkedState l s i))
    (cipher : CipherHost p l f text (checkedState l s i))
    (peer : Peer (packetScope l f text)) (tick : Nat) :
    ∃ a tr out, prepare i = .ok a ∧ h = (clear i a).size ∧ n = (resultBytes i a).size ∧
      l.expected i = .ok ⟨clear i a,resultBytes i a⟩ ∧
      SuccessRun p calls l f i a text peer tick s tr out ∧
      StackChanges l f text s.mem (checkedState l s i).mem ∧
      out.pc = continuation s ∧ out.sp = s.sp ∧ out.status = .Running ∧
      out.readReg64 .x0 = 0#64 ∧
      (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 30 →
        out.readReg64 (.gpr r) = s.readReg64 (.gpr r)) ∧
      fixedRegs out = fixedRegs s ∧
      Outputs out.mem l i a ∧
      ReturnFrame l f text (checkedState l s i).mem out.mem := by
  obtain ⟨guard,stable,_,a,ok,s₁,s₂,reference,_,blocks,mid,plain,u,header,
      first,ambient,frame,initial,ready⟩ :=
    start_encoding copy store w arch ptr entry data choice abi input host
  have current := cipher.initial.advance ambient frame.toReturnFrame
  obtain ⟨wire,target,published,last,returned,kept,outputs,platformWire⟩ :=
    publish_wire copy w arch (buffer_sizes w.valid ok) entry.relocations cipher current peer tick initial ready
  have protectedFrame := frame.toReturnFrame.join kept
  obtain ⟨ops,out,ending,pc,sp,live,_,zero,regs,finishKept,final,preserved⟩ :=
    return_success w arch ptr entry last
      protectedFrame outputs
  exact ⟨a,⟨blocks,plain,wire,ops⟩,out,ok,s₁,s₂,reference,
    ⟨guard,mid,u,target,header,first,published,ending⟩,
    stable,pc,sp,live,zero,regs,
    finishKept.fixed.trans (platformWire.trans (ambient.fixed.trans checked_fixed)),final,preserved⟩

end Discv5.PacketEncode.ARM64
