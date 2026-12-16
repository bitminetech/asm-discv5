import ImportedProofs.Discv5PacketEncode.ARM64EnterBody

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

theorem start_encoding (copy : Equal Copy.ARM64.requirements)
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
    (host : HeaderHost s.pc p l f text (checkedState l s i)) :
    let t := checkedState l s i
    Path s.pc calls s (checkTrace p l s i) t ∧
    StackChanges l f text s.mem t.mem ∧ Arguments t.mem l i ∧
    ∃ a, prepare i = .ok a ∧ h = (clear i a).size ∧ n = (resultBytes i a).size ∧
      l.expected i = .ok ⟨clear i a,resultBytes i a⟩ ∧ (i.flag = 2 → l.recordUsed i) ∧
      ∃ events mid block u,
        HeaderRun (HeaderBlock s.pc p calls l f i a text) (headerOrder i.flag) t events mid ∧
        SupplyBlock s.pc p calls l f i a .plain mid block u ∧
        Ambient t u ∧ BodyFrame l f text t.mem u.mem ∧
        AtBody s.pc p calls l f i a text 112 u ∧ MaskReady u.mem l f i a := by
  obtain ⟨run,stable,args,a,ok,s₁,s₂,reference,record,initial⟩ :=
    enter_body w arch ptr entry data choice abi input host
  refine ⟨run,stable,args,a,ok,s₁,s₂,reference,record,?_⟩
  exact reach_mask copy store w ok record entry.relocations arch initial.host
    initial.pc initial.regs initial.stack args

end Discv5.PacketEncode.ARM64
