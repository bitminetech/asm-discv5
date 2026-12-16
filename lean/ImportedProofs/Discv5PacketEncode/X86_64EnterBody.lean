import ImportedProofs.Discv5PacketEncode.X86_64PrologueFrame
import ImportedProofs.Discv5PacketEncode.X86_64ReachMask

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

theorem enter_body (w : Workspace l f i text)
    (arch : f.isa = .x86_64) (ptr : f.sp = s.regs.rsp)
    (entry : SaveEntry p calls s)
    (data : GuardInputs s i.flag.toBitVec l.recordCount
      (BitVec.ofNat 64 i.message.size) (BitVec.ofNat 64 l.packet.bytes))
    {h n : Nat} (choice : l.statusChoice i = .write h n)
    (abi : s.regs.rdi = l.head ∧ s.regs.rsi = l.dest ∧ s.regs.rdx = l.key ∧
      s.regs.rcx = l.message.base ∧ s.regs.r8 = l.packet.base)
    (input : Arguments (byteView s.mem) l i)
    (host : HeaderHost s.rip p g l f text (checkedState l s i)) :
    let t := checkedState l s i
    Path s.rip s (checkTrace l s i) t ∧
    StackChanges l f text (byteView s.mem) (byteView t.mem) ∧ Arguments (byteView t.mem) l i ∧
    ∃ a, prepare i = .ok a ∧ h = (clear i a).size ∧ n = (resultBytes i a).size ∧
      l.expected i = .ok ⟨clear i a,resultBytes i a⟩ ∧ (i.flag = 2 → l.recordUsed i) ∧
      AtBody s.rip p calls g l f i a text 41 t := by
  let t := checkedState l s i
  obtain ⟨run,pc,refs,lengths,correct⟩ :=
    accepted_run w.valid entry data choice
  obtain ⟨sp,stable⟩ := checked_stack w arch ptr entry
  obtain ⟨a,ok,s1,s2,reference,_,_,record⟩ := correct
  subst h
  subst n
  obtain ⟨head,dest,key,message,out,flag⟩ := refs
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := abi
  have regs : BodyRegisters t l i :=
    ⟨head.trans h₁,dest.trans h₂,key.trans h₃,message.trans h₄,out.trans h₅,flag⟩
  exact ⟨run,stable,stable.arguments w input,a,ok,rfl,rfl,reference,record,
    host,pc,regs,sp,lengths.1,lengths.2.1⟩

end Discv5.PacketEncode.X86_64
