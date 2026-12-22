import ImportedProofs.Secp256k1Sign.WhoStoredX86_64
import ImportedProofs.Secp256k1Sign.WhoFlagged

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.Random.X86_64 (output ABI)

set_option maxRecDepth 42000
set_option maxHeartbeats 2000000

variable {s u v : Cpu} {i : Input} {j : Nat} {l : LinkLayout}

open Crypto.X86_64 (byteView byteView_read byteView_write64)
structure Sending (s : Cpu) (i : Input) (j : Nat) (u : Cpu) : Prop where
  stack : u.regs.rsp = s.regs.rsp - 56
  live : u.ms = none
  slot : u.regs.rbx = request i j
  state : u.regs.rbp = i.layout.state
  work : u.regs.r15 = i.layout.scratch.base
  header : u.regs.r12 = i.layout.header.base
  chosen : u.regs.r13 = (chosenSlot i).base

structure InCall (s : Cpu) (i : Input) (j : Nat) (u : Cpu) : Prop where
  stack : u.regs.rsp = s.regs.rsp - 64
  live : u.ms = none
  slot : u.regs.rbx = request i j
  state : u.regs.rbp = i.layout.state
  work : u.regs.r15 = i.layout.scratch.base
  header : u.regs.r12 = i.layout.header.base
  chosen : u.regs.r13 = (chosenSlot i).base

structure SampleCall (l : LinkLayout) (s : Cpu) (i : Input) (j : Nat) (d : Sample)
    (backPC : BitVec 64) (u : Cpu) : Prop extends InCall s i j u where
  pc : u.rip = target l s.rip d.edge
  back : u.mem.readSize .q u.regs.rsp = s.rip + backPC
  source : u.regs.rdi = i.layout.state
  dest : output u = d.region i

theorem HeaderActive.iv (h : HeaderActive s i j v) (ip : v.rip = s.rip + 282)
    (selected : v.regs.rax = (chosenSlot i).base)
    (ok : canonical (target l s.rip .drawIV) = true) (apart : PushClear s i) :
    SampleCall l s i j .iv 319 (invokeSite l .drawIV v) ∧
    ∀ p, held i p → (byteView (invokeSite l .drawIV v).mem).read8 p =
      (flagged i (byteView v.mem)).read8 p := by
  obtain ⟨pc,live,_,sp,work,slot,state,header,chosen,mem,a,b,c⟩ := draw_iv v h.live
  have pos : (execute (drawArgs .iv) v).rip = s.rip + 314 := by rw [pc,ip,BitVec.add_assoc]; rfl
  have hdr : v.regs.get .r12 = i.layout.header.base := h.header
  have got : v.regs.get .rax = (chosenSlot i).base := selected
  rw [hdr] at b mem
  rw [got] at mem
  have call : execute (block l (.call .drawIV)) (execute (drawArgs .iv) v) =
      enter l .drawIV s.rip (execute (drawArgs .iv) v) :=
    call_effect l .drawIV s.rip _ live pos ok
  have args : block l (.args .drawIV) = drawArgs .iv := draw_decoded l .iv
  rw [invokeSite,args,call]
  generalize execute (drawArgs .iv) v = z at *
  have st : z.regs.get .rsp - 8#64 = s.regs.rsp - 64 := by
    rw [sp,show v.regs.get .rsp = _ from h.stack,BitVec.sub_sub]; rfl
  refine ⟨⟨⟨st,live,slot.trans h.slot,state.trans h.state,work.trans h.work,
    header.trans h.header,chosen.trans selected⟩,rfl,?_,a.trans h.state,?_⟩,?_⟩
  · exact Crypto.X86_64.read64_write64 _ _ _
  · change Crypto.Baseline.Region.mk (z.regs.get .rsi) (z.regs.get .rdx).toNat = _
    rw [b,c]
    rfl
  · intro p hit
    have same : (byteView z.mem) = flagged i (byteView v.mem) := by
      rw [mem,byteView_write64,byteView_write64]; rfl
    rw [← same,byteView_read,byteView_read]
    change (z.mem.writeSize .q (z.regs.get .rsp - 8#64) _).read p = _
    rw [st,Mem.writeSize,Discv5.Bucket.X86_64.writeN_outside]
    exact apart p hit

theorem Sending.suffix (h : Sending s i j v) (ip : v.rip = s.rip + 358)
    (ok : canonical (target l s.rip .drawTail) = true) (apart : PushClear s i) :
    SampleCall l s i j .suffix 376 (invokeSite l .drawTail v) ∧
    ∀ p, held i p → (byteView (invokeSite l .drawTail v).mem).read8 p =
      (byteView v.mem).read8 p := by
  obtain ⟨pc,live,_,mem,sp,work,slot,state,header,chosen,a,b,c⟩ := draw_suffix v h.live
  have pos : (execute (drawArgs .suffix) v).rip = s.rip + 371 := by rw [pc,ip,BitVec.add_assoc]; rfl
  have hdr : v.regs.get .r12 = i.layout.header.base := h.header
  rw [hdr] at b
  have call : execute (block l (.call .drawTail)) (execute (drawArgs .suffix) v) =
      enter l .drawTail s.rip (execute (drawArgs .suffix) v) :=
    call_effect l .drawTail s.rip _ live pos ok
  have args : block l (.args .drawTail) = drawArgs .suffix := draw_decoded l .suffix
  rw [invokeSite,args,call]
  generalize execute (drawArgs .suffix) v = z at *
  have st : z.regs.get .rsp - 8#64 = s.regs.rsp - 64 := by
    rw [sp,show v.regs.get .rsp = _ from h.stack,BitVec.sub_sub]; rfl
  refine ⟨⟨⟨st,live,slot.trans h.slot,state.trans h.state,work.trans h.work,
    header.trans h.header,chosen.trans h.chosen⟩,rfl,?_,a.trans h.state,?_⟩,?_⟩
  · exact Crypto.X86_64.read64_write64 _ _ _
  · change Crypto.Baseline.Region.mk (z.regs.get .rsi) (z.regs.get .rdx).toNat = _
    rw [b,c,show i.layout.header.base = i.layout.scratch.base + 1200 from rfl,BitVec.add_assoc]
    rfl
  · intro p hit
    have same : (byteView z.mem) = byteView v.mem := by
      rw [mem]
    rw [← same,byteView_read,byteView_read]
    change (z.mem.writeSize .q (z.regs.get .rsp - 8#64) _).read p = _
    rw [st,Mem.writeSize,Discv5.Bucket.X86_64.writeN_outside]
    exact apart p hit

end Discv5.OnWhoareyou.X86_64
