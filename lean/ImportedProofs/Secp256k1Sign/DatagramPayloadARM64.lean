import ImportedProofs.Secp256k1Sign.DatagramStaging
import ImportedProofs.Secp256k1Sign.DatagramCopyARM64
import ImportedProofs.Secp256k1Sign.DatagramNormalizeARM64

namespace Discv5.OnDatagram.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.P256.ModPow.ARM64 (address)
open Crypto.X25519.Mul.ARM64 (mov)
open Discv5.IDVerify.ARM64 (move_effect address_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 8000000
set_option maxRecDepth 56000

open Discv5.Copy.ARM64 (Entry)

attribute [local irreducible] runDecoded Memory.read64 Memory.write64

def toPayload (l : LinkLayout) (s : State) :=
  runDecoded (block l (.call .copyPacket)) (runDecoded packetArgs s)

theorem payload_entry {b : Buffers} {i : Input} (l : LinkLayout) (base : Word) (s : State)
    (pc : s.pc = base+72) (ok : PacketAccess s)
    (ctx : incoming s = b.scratch) (ev : s.readReg64 .x19 = b.event)
    (valid : i.Valid) (data : Encoded b i s.mem.read8) (sep : Apart (b.event+48) 8 (b.scratch+8080) 24)
    (ready : Entry (toPayload l s)) :
    let t := toPayload l s
    MoveEntry (b.dataSite (target l base .copyPacket) (base+120) s.sp i.packet.size) t ∧
    t.mem = packetMemory s.mem b ∧ t.readReg64 .x20 = b.scratch+8080 ∧
    t.readReg64 (.gpr 28) = b.scratch ∧ t.readReg64 .x19 = b.event := by
  obtain ⟨ip,_,sp,root,event,start,mem,dst,src,len⟩ := packet_effect s ok
  rw [pc,BitVec.add_assoc] at ip
  have call : toPayload l s =
      ((runDecoded packetArgs s).writeReg64 .lr ((runDecoded packetArgs s).pc+4)).setPC
        (target l base .copyPacket) := call_effect l .copyPacket base _ ip
  have eq : offsetMem s = packetMemory s.mem b := by
    simp only [offsetMem,sizeMem,countMem,eventLen,ctx,ev,packetMemory,writePrefix,
      BitVec.add_assoc]
    rfl
  have count : (runDecoded packetArgs s |>.readReg64 .x2).toNat = i.packet.size := by
    rw [len,mem,eq,eventLen,ev]
    exact (staged data sep valid).2
  rw [call] at ready
  dsimp only
  rw [call]
  refine ⟨⟨ready,rfl,dst.trans (congrArg (· + 8104) ctx),src.trans (congrArg (· + 56) ev),
    count,sp,?_⟩,mem.trans eq,start.trans (congrArg (· + 8080) ctx),root.trans ctx,event.trans ev⟩
  change (runDecoded packetArgs s).pc + 4 = base+120
  rw [ip,BitVec.add_assoc]
  rfl

end Discv5.OnDatagram.ARM64
