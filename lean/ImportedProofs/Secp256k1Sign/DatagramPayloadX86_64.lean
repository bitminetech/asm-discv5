import ImportedProofs.Secp256k1Sign.DatagramStaging
import ImportedProofs.Secp256k1Sign.DatagramCopyX86_64
import ImportedProofs.Secp256k1Sign.DatagramNormalizeX86_64

namespace Discv5.OnDatagram.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (move move_effect)

set_option maxHeartbeats 8000000
set_option maxRecDepth 56000

open Discv5.Copy.X86_64 (Entry Grants)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)

attribute [local irreducible] Mem.readSize Mem.writeSize Arm64.Memory.read64 Arm64.Memory.write64

def toPayload (l : LinkLayout) (s : Cpu) :=
  execute (block l (.call .copyPacket)) (execute packetArgs s)

theorem payload_entry {b : Buffers} {i : Input} {g : Grants} (l : LinkLayout) (base : Word) (s : Cpu)
    (pc : s.rip = base+61) (live : s.ms = none) (hit : canonical (target l base .copyPacket) = true)
    (ctx : s.regs.get .r15 = b.scratch) (ev : s.regs.get .rbx = b.event)
    (valid : i.Valid) (data : Encoded b i (byteView s.mem).read8)
    (sep : Apart (b.event+48) 8 (b.scratch+8080) 24) (ready : Entry g (toPayload l s)) :
    let t := toPayload l s
    MoveEntry (b.dataSite (target l base .copyPacket) (base+109) (s.regs.rsp-8) i.packet.size) g t ∧
    byteView t.mem = (packetMemory (byteView s.mem) b).write64 (s.regs.rsp-8) (base+109) ∧
      t.regs.rbp = b.scratch+8080 ∧ t.regs.r15 = b.scratch ∧ t.regs.rbx = b.event := by
  obtain ⟨ip,ok,_,sp,event,root,start,mem,dst,src,len⟩ := packet_effect s live
  rw [pc,BitVec.add_assoc] at ip
  have call : toPayload l s = enter l .copyPacket base (execute packetArgs s) :=
    call_effect l .copyPacket base _ ok ip hit
  have eq : byteView (execute packetArgs s).mem = packetMemory (byteView s.mem) b := by
    rw [mem,ctx,ev,byteView_write64,byteView_write64,byteView_write64,byteView_read64]
    simp only [packetMemory,writePrefix,BitVec.add_assoc]
    rfl
  have count : ((execute packetArgs s).regs.get .rdx).toNat = i.packet.size := by
    rw [len,byteView_read64,eq,ev]
    exact (staged data sep valid).2
  rw [call] at ready
  dsimp only
  rw [call]
  refine ⟨⟨ready,rfl,dst.trans (congrArg (· + 8104) ctx),src.trans (congrArg (· + 56) ev),
    count,congrArg (· - 8) sp,?_⟩,?_,start.trans (congrArg (· + 8080) ctx),root.trans ctx,event.trans ev⟩
  · exact Crypto.X86_64.read64_write64 _ _ _
  · change byteView ((execute packetArgs s).mem.writeSize .q
      ((execute packetArgs s).regs.get .rsp-8) (base+109)) = _
    rw [byteView_write64,eq,sp]
    rfl

end Discv5.OnDatagram.X86_64
