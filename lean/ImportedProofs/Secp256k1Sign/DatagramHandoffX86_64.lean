import ImportedProofs.Secp256k1Sign.DatagramDecoder
import ImportedProofs.Secp256k1Sign.DatagramDecoderX86_64

namespace Discv5.OnDatagram.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (move move_effect)

set_option maxHeartbeats 8000000
set_option maxRecDepth 56000

open Discv5.PacketDecode.X86_64 (Entry)
open Crypto.X86_64 (byteView byteView_read64)

attribute [local irreducible] Mem.readSize Mem.writeSize

def toDecoder (l : LinkLayout) (s : Cpu) :=
  execute (block l (.call .packetDecode)) (execute decodeArgs s)

def decodeSite (l : LinkLayout) (base : Word) (b : Buffers) (stack : Word) :=
  b.decoder (target l base .packetDecode) (base+132) (stack-8)

theorem handoff (l : LinkLayout) (base : Word) (b : Buffers) (s : Cpu)
    (pc : s.rip = base+109) (live : s.ms = none) (hit : canonical (target l base .packetDecode) = true)
    (ctx : s.regs.get .r15 = b.scratch) (packet : s.regs.get .rbp = b.scratch+8080)
    (state : (byteView s.mem).read64 (b.scratch+8) = b.state) :
    let t := toDecoder l s
    t.rip = target l base .packetDecode ∧ t.mem.readSize .q t.regs.rsp = base+132 ∧
    t.mem = s.mem.writeSize .q (s.regs.rsp-8) (base+132) ∧ t.regs.rsp = s.regs.rsp-8 ∧
    t.ms = none ∧ t.regs.r15 = b.scratch ∧ t.regs.rdi = b.scratch+8080 ∧
    t.regs.rsi = b.state+72 ∧ t.regs.rdx = b.scratch+136 := by
  obtain ⟨ip,ok,_,mem,sp,root,src,id,out⟩ := decode_effect s live
  rw [pc,BitVec.add_assoc] at ip
  have call : toDecoder l s = enter l .packetDecode base (execute decodeArgs s) :=
    call_effect l .packetDecode base _ ok ip hit
  rw [ctx,byteView_read64,state] at id
  dsimp only
  rw [call]
  refine ⟨rfl,Crypto.X86_64.read64_write64 _ _ _,?_,congrArg (· - 8) sp,ok,root.trans ctx,
    src.trans packet,id,out.trans (congrArg (· + 136) ctx)⟩
  change (execute decodeArgs s).mem.writeSize .q ((execute decodeArgs s).regs.get .rsp-8) (base+132) = _
  rw [mem,sp]
  rfl

def decoder_entry {i : Input} (l : LinkLayout) (base : Word) (b : Buffers) (s : Cpu)
    (pc : s.rip = base+109) (live : s.ms = none) (hit : canonical (target l base .packetDecode) = true)
    (ctx : s.regs.get .r15 = b.scratch) (packet : s.regs.get .rbp = b.scratch+8080)
    (state : (byteView s.mem).read64 (b.scratch+8) = b.state)
    (g : PacketDecode.X86_64.Program) (wrapper : g.wrapper = target l base .packetDecode)
    (a : Crypto.Baseline.Authority) (entry : Entry g a (toDecoder l s) i.inbound i.node) :
    DecodeEntry g (decodeSite l base b s.regs.rsp) i (toDecoder l s) :=
  let shape := handoff l base b s pc live hit ctx packet state
  ⟨a,entry,wrapper,shape.2.2.2.1,shape.2.2.2.2.2.2.1,shape.2.2.2.2.2.2.2.1,
    shape.2.2.2.2.2.2.2.2,shape.2.1⟩

end Discv5.OnDatagram.X86_64
