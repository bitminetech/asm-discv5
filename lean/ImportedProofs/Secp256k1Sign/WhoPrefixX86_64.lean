import ImportedProofs.Secp256k1Sign.WhoSenderX86_64
import ImportedProofs.Secp256k1Sign.WhoLateX86_64
import ImportedProofs.Secp256k1Sign.WhoIV

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.SendMessage.X86_64 (PrefixEffect)

set_option maxRecDepth 42000
set_option maxHeartbeats 2400000

variable {s t u v : Cpu} {i k : Input} {j : Nat} {l : LinkLayout}


structure CounterCall (l : LinkLayout) (s : Cpu) (i : Input) (j : Nat) (u : Cpu) : Prop
    extends InCall s i j u where
  pc : u.rip = target l s.rip .storeCounter
  back : u.mem.readSize .q u.regs.rsp = s.rip + 358
  dst : u.regs.rdi = i.layout.nonce.base
  value : u.regs.rsi = 1
  len : u.regs.rdx = 4

theorem Sending.store_counter (h : Sending s i j v) (ip : v.rip = s.rip + 338)
    (ok : canonical (target l s.rip .storeCounter) = true) (apart : PushClear s i) :
    CounterCall l s i j (invokeSite l .storeCounter v) ∧
    ∀ p, held i p → (byteView (invokeSite l .storeCounter v).mem).read8 p = (byteView v.mem).read8 p := by
  obtain ⟨pc,live,_,mem,sp,work,slot,state,_,header,ch,a,b,c⟩ := prepare_store_counter v h.live
  rw [show v.regs.get .r12 = _ from h.header,show i.layout.header.base = i.layout.scratch.base + 1200 from rfl,BitVec.add_assoc] at a
  have pos : (execute storeCounterArgs v).rip = s.rip + 353 := by rw [pc,ip,BitVec.add_assoc]; rfl
  have call : execute (block l (.call .storeCounter)) (execute storeCounterArgs v) =
      enter l .storeCounter s.rip (execute storeCounterArgs v) :=
    call_effect l .storeCounter s.rip _ live pos ok
  rw [invokeSite,store_counter_decoded,call]
  generalize execute storeCounterArgs v = z at *
  have st : z.regs.get .rsp - 8#64 = s.regs.rsp - 64 := by
    rw [sp,show v.regs.get .rsp = _ from h.stack,BitVec.sub_sub]; rfl
  refine ⟨⟨⟨st,live,slot.trans h.slot,state.trans h.state,work.trans h.work,
    header.trans h.header,ch.trans h.chosen⟩,rfl,Crypto.X86_64.read64_write64 _ _ _,a,b,c⟩,?_⟩
  intro p hit
  rw [byteView_read,byteView_read]
  change (z.mem.writeSize .q (z.regs.get .rsp - 8#64) _).read p = _
  rw [st,mem,Mem.writeSize,Discv5.Bucket.X86_64.writeN_outside]
  exact apart p hit

end Discv5.OnWhoareyou.X86_64
