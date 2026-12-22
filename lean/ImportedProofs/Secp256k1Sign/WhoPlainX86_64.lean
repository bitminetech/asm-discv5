import ImportedProofs.Secp256k1Sign.WhoPlain
import ImportedProofs.Secp256k1Sign.WhoIncludeX86_64
import ImportedProofs.Secp256k1Sign.WhoMessageX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.SendMessage.X86_64 (PrefixEffect)

set_option maxRecDepth 42000
set_option maxHeartbeats 2400000

variable {s t u v : Cpu} {i k : Input} {j : Nat} {l : LinkLayout}


structure MessageCall (l : LinkLayout) (s : Cpu) (i : Input) (j : Nat) (u : Cpu) : Prop
    extends InCall s i j u where
  pc : u.rip = target l s.rip .message
  back : u.mem.readSize .q u.regs.rsp = s.rip + 466
  ctx : u.regs.rdi = i.layout.scratch.base
  addr : u.regs.rsi = request i j

theorem Sending.message (h : Sending s i j v) (ip : v.rip = s.rip + 455)
    (ok : canonical (target l s.rip .message) = true) (apart : PushClear s i) :
    MessageCall l s i j (invokeSite l .message v) ∧
    ∀ p, held i p → (byteView (invokeSite l .message v).mem).read8 p = (byteView v.mem).read8 p := by
  obtain ⟨pc,live,_,mem,sp,work,slot,state,_,header,ch,a,b⟩ := prepare_message v h.live
  have pos : (execute messageArgs v).rip = s.rip + 461 := by rw [pc,ip,BitVec.add_assoc]; rfl
  have call : execute (block l (.call .message)) (execute messageArgs v) =
      enter l .message s.rip (execute messageArgs v) :=
    call_effect l .message s.rip _ live pos ok
  rw [invokeSite,message_decoded,call]
  generalize execute messageArgs v = z at *
  have st : z.regs.get .rsp - 8#64 = s.regs.rsp - 64 := by
    rw [sp,show v.regs.get .rsp = _ from h.stack,BitVec.sub_sub]; rfl
  refine ⟨⟨⟨st,live,slot.trans h.slot,state.trans h.state,work.trans h.work,
    header.trans h.header,ch.trans h.chosen⟩,rfl,Crypto.X86_64.read64_write64 _ _ _,a.trans h.work,b.trans h.slot⟩,?_⟩
  intro p hit
  rw [byteView_read,byteView_read]
  change (z.mem.writeSize .q (z.regs.get .rsp - 8#64) _).read p = _
  rw [st,mem,Mem.writeSize,Discv5.Bucket.X86_64.writeN_outside]
  exact apart p hit

variable {pt : Vector UInt8 33} {keys : EthLibIdentity.Networking.Discv5.SessionKeys}
    {sig : ByteArray}

theorem Sending.skip_record (h : Sending s i j v) (data : Comparing i pt keys sig (byteView v.mem))
    (ip : v.rip = s.rip + (if older i then 420 else 455))
    (no : older i = false) :
    Sending s i j v ∧ v.rip = s.rip + 455 ∧ ForMessage i pt keys sig (byteView v.mem) :=
  ⟨h,by simpa only [no,Bool.false_eq_true,if_false] using ip,data.skip no⟩

theorem RecordCopy.include_record {g tr}
    (h : RecordCopy l s i j u) (data : Comparing i pt keys sig (byteView v.mem))
    (valid : i.layout.Valid i.send) (input : i.Valid) (yes : older i = true)
    (prior : ∀ q, held i q → (byteView u.mem).read8 q = (markedRecord i (byteView v.mem)).read8 q)
    (entry : Copy.X86_64.Entry g u) (run : Copy.X86_64.Completed u t tr) :
    Sending s i j t ∧ t.rip = s.rip + 455 ∧ ForMessage i pt keys sig (byteView t.mem) := by
  obtain ⟨active,ip,moved⟩ := h.leave entry run
  exact ⟨active,ip,data.include_record valid input yes moved (fun _ _ _ _ eq => eq) prior
    (fun _ _ => rfl)⟩

theorem Sending.to_message (h : Sending s i j v) (ip : v.rip = s.rip + 455)
    (data : ForMessage i pt keys sig (byteView v.mem))
    (valid : i.layout.Valid i.send) (input : i.Valid) (w : waiting i = some j)
    (ok : canonical (target l s.rip .message) = true) (apart : PushClear s i) :
    let u := invokeSite l .message v
    MessageCall l s i j u ∧ MessageArgs i j u ∧ ForMessage i pt keys sig (byteView u.mem) := by
  obtain ⟨call,same⟩ := h.message ip ok apart
  have kept := data.keep (n := (byteView (invokeSite l .message v).mem)) valid input same
  exact ⟨call,⟨kept.state.message valid input w,call.ctx,call.addr⟩,kept⟩

end Discv5.OnWhoareyou.X86_64
