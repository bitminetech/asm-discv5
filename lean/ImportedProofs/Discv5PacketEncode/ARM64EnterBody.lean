import ImportedProofs.Discv5PacketEncode.ARM64PrologueFrame
import ImportedProofs.Discv5PacketEncode.ARM64ReachMask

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

theorem enter_body (w : Workspace l f i text)
    (arch : f.isa = .arm64) (ptr : f.sp = s.sp)
    (entry : SaveEntry p calls s)
    (data : GuardInputs s i.flag.toBitVec l.recordCount
      (BitVec.ofNat 64 i.message.size) (BitVec.ofNat 64 l.packet.bytes))
    {h n : Nat} (choice : l.statusChoice i = .write h n)
    (abi : s.readReg64 .x0 = l.head ∧ s.readReg64 .x1 = l.dest ∧ s.readReg64 .x2 = l.key ∧
      s.readReg64 .x3 = l.message.base ∧ s.readReg64 .x4 = l.packet.base)
    (input : Arguments s.mem l i)
    (host : HeaderHost s.pc p l f text (checkedState l s i)) :
    let t := checkedState l s i
    Path s.pc calls s (checkTrace p l s i) t ∧
    StackChanges l f text s.mem t.mem ∧ Arguments t.mem l i ∧
    ∃ a, prepare i = .ok a ∧ h = (clear i a).size ∧ n = (resultBytes i a).size ∧
      l.expected i = .ok ⟨clear i a,resultBytes i a⟩ ∧ (i.flag = 2 → l.recordUsed i) ∧
      AtBody s.pc p calls l f i a text 43 t := by
  let t := checkedState l s i
  obtain ⟨run,pc,refs,lengths,correct⟩ :=
    accepted_run w.valid entry data choice
  obtain ⟨sp,stable⟩ := checked_stack w arch ptr entry
  obtain ⟨a,ok,s1,s2,reference,_,_,record⟩ := correct
  subst h
  subst n
  obtain ⟨head,dest,key,message,out,flag⟩ := refs
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := abi
  have regs : BodyRegisters t l i a :=
    ⟨head.trans h₁,dest.trans h₂,key.trans h₃,message.trans h₄,out.trans h₅,flag,lengths.1,lengths.2⟩
  exact ⟨run,stable,stable.arguments w input,a,ok,rfl,rfl,reference,record,
    host,pc,regs,sp⟩

end Discv5.PacketEncode.ARM64
