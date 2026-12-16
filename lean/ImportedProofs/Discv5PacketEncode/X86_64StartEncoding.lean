import ImportedProofs.Discv5PacketEncode.X86_64EnterBody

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

theorem start_encoding (copy : Equal Copy.X86_64.requirements)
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
    (host : HeaderHost s.rip p g l f text (checkedState l s i)) :
    let t := checkedState l s i
    Path s.rip s (checkTrace l s i) t ∧
    StackChanges l f text (byteView s.mem) (byteView t.mem) ∧ Arguments (byteView t.mem) l i ∧
    ∃ a, prepare i = .ok a ∧ h = (clear i a).size ∧ n = (resultBytes i a).size ∧
      l.expected i = .ok ⟨clear i a,resultBytes i a⟩ ∧ (i.flag = 2 → l.recordUsed i) ∧
      ∃ events mid block u,
        HeaderRun (HeaderBlock s.rip p calls g l f i a text) (headerOrder i.flag) t events mid ∧
        SupplyBlock s.rip p calls g l f i a .plain mid block u ∧
        Ambient t u ∧ BodyFrame l f text (byteView t.mem) (byteView u.mem) ∧
        AtBody s.rip p calls g l f i a text 110 u ∧ MaskReady (byteView u.mem) l f i a := by
  obtain ⟨run,stable,args,a,ok,s₁,s₂,reference,record,initial⟩ :=
    enter_body w arch ptr entry data choice abi input host
  refine ⟨run,stable,args,a,ok,s₁,s₂,reference,record,?_⟩
  exact reach_mask copy store w ok record entry.relocations arch data.canon initial.host
    initial.pc initial.regs initial.stack initial.lengths args

end Discv5.PacketEncode.X86_64
