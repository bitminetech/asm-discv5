import ImportedProofs.Secp256k1Sign.WhoPayload
import ImportedProofs.Secp256k1Sign.WhoBodyX86_64
import ImportedProofs.Secp256k1Sign.WhoEncodeX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read byteView_write64)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.SendMessage.X86_64 (PrefixEffect)

set_option maxRecDepth 42000
set_option maxHeartbeats 2400000

variable {s t u v : Cpu} {i k : Input} {j : Nat} {l : LinkLayout}


structure EncodeCall (l : LinkLayout) (s : Cpu) (i : Input) (j : Nat) (u : Cpu) : Prop
    extends InCall s i j u where
  pc : u.rip = target l s.rip .encode
  back : u.mem.readSize .q u.regs.rsp = s.rip + 525
  head : u.regs.rdi = (encoder i j).head
  dest : u.regs.rsi = (encoder i j).dest
  key : u.regs.rdx = (encoder i j).key
  msg : u.regs.rcx = (encoder i j).message.base
  packet : u.regs.r8 = (encoder i j).packet.base

theorem Sending.encode (h : Sending s i j v) (ip : v.rip = s.rip + 466)
    (ok : canonical (target l s.rip .encode) = true) (apart : PushClear s i) :
    EncodeCall l s i j (invokeSite l .encode v) ∧
    ∀ p, held i p → (byteView (invokeSite l .encode v).mem).read8 p = (initialise (byteView v.mem) i.layout.output.base 1304).read8 p := by
  obtain ⟨pc,live,_,mem,sp,work,slot,state,_,header,ch,a,b,c,d,e⟩ := prepare_encode v h.live
  rw [show v.regs.get .r13 = _ from h.chosen,selected_key i j] at c
  rw [show v.regs.get .r15 = _ from h.work] at mem d e
  have pos : (execute encodeArgs v).rip = s.rip + 520 := by rw [pc,ip,BitVec.add_assoc]; rfl
  have call : execute (block l (.call .encode)) (execute encodeArgs v) =
      enter l .encode s.rip (execute encodeArgs v) :=
    call_effect l .encode s.rip _ live pos ok
  rw [invokeSite,encode_decoded,call]
  generalize execute encodeArgs v = z at *
  have st : z.regs.get .rsp - 8#64 = s.regs.rsp - 64 := by
    rw [sp,show v.regs.get .rsp = _ from h.stack,BitVec.sub_sub]; rfl
  refine ⟨⟨⟨st,live,slot.trans h.slot,state.trans h.state,work.trans h.work,
    header.trans h.header,ch.trans h.chosen⟩,rfl,Crypto.X86_64.read64_write64 _ _ _,a.trans h.header,b.trans h.slot,c,d,e⟩,?_⟩
  intro p hit
  have keep : byteView z.mem = initialise (byteView v.mem) i.layout.output.base 1304 := by
    rw [mem,byteView_write64,byteView_write64,byteView_write64,output_stores]
  rw [← keep,byteView_read,byteView_read]
  change (z.mem.writeSize .q (z.regs.get .rsp - 8#64) _).read p = _
  rw [st,Mem.writeSize,Discv5.Bucket.X86_64.writeN_outside]
  exact apart p hit

end Discv5.OnWhoareyou.X86_64
