import ImportedProofs.Secp256k1Sign.DatagramDecoder
import ImportedProofs.Secp256k1Sign.DatagramDecoderARM64

namespace Discv5.OnDatagram.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.P256.ModPow.ARM64 (address)
open Crypto.X25519.Mul.ARM64 (mov)
open Discv5.IDVerify.ARM64 (move_effect address_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 8000000
set_option maxRecDepth 56000

open Discv5.PacketDecode.ARM64 (Entry imageRegion)
open Crypto.Baseline (Region)

attribute [local irreducible] runDecoded Memory.read64

def toDecoder (l : LinkLayout) (s : State) :=
  runDecoded (block l (.call .packetDecode)) (runDecoded decodeArgs s)

def decodeSite (l : LinkLayout) (base : Word) (b : Buffers) (stack : Word) :=
  b.decoder (target l base .packetDecode) (base+140) stack

theorem handoff (l : LinkLayout) (base : Word) (b : Buffers) (s : State)
    (pc : s.pc = base+120) (access : s.mem.canRead (incoming s + 8) 8 = true)
    (ctx : incoming s = b.scratch) (packet : s.readReg64 .x20 = b.scratch+8080)
    (state : s.mem.read64 (b.scratch+8) = b.state) :
    let t := toDecoder l s
    t.pc = target l base .packetDecode ∧ t.readReg64 .lr = base+140 ∧
    t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = s.status ∧ incoming t = b.scratch ∧
    t.readReg64 .x0 = b.scratch+8080 ∧ t.readReg64 .x1 = b.state+72 ∧
    t.readReg64 .x2 = b.scratch+136 := by
  obtain ⟨ip,mem,live,sp,root,src,id,out⟩ := decode_effect s access
  rw [pc,BitVec.add_assoc] at ip
  have call : toDecoder l s =
      ((runDecoded decodeArgs s).writeReg64 .lr ((runDecoded decodeArgs s).pc+4)).setPC
        (target l base .packetDecode) := call_effect l .packetDecode base _ ip
  rw [ctx,state] at id
  dsimp only
  rw [call]
  refine ⟨rfl,?_,mem,sp,live,root.trans ctx,src.trans packet,id,out.trans (congrArg (· + 136) ctx)⟩
  change (runDecoded decodeArgs s).pc + 4 = base+140
  rw [ip,BitVec.add_assoc]
  rfl

theorem decoder_entry {i : Input} (l : LinkLayout) (base : Word) (b : Buffers) (s : State)
    (pc : s.pc = base+120) (access : s.mem.canRead (incoming s + 8) 8 = true)
    (ctx : incoming s = b.scratch) (packet : s.readReg64 .x20 = b.scratch+8080)
    (state : s.mem.read64 (b.scratch+8) = b.state)
    (g : Decoder) (entry : Entry (target l base .packetDecode) g.copy g.ctr g.loadBE g.calls
      (toDecoder l s) i.inbound i.node)
    (copy : (⟨g.copy,48⟩ : Region).Disjoint (imageRegion (target l base .packetDecode)))
    (load : (⟨g.loadBE,32⟩ : Region).Disjoint (imageRegion (target l base .packetDecode))) :
    DecodeEntry g (decodeSite l base b s.sp) i (toDecoder l s) := by
  obtain ⟨_,link,_,sp,_,_,src,id,out⟩ := handoff l base b s pc access ctx packet state
  exact ⟨entry,copy,load,sp,src,id,out,link⟩

end Discv5.OnDatagram.ARM64
