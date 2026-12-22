import ImportedProofs.Secp256k1Sign.WhoParties
import ImportedProofs.Secp256k1Sign.WhoDrewX86_64
import ImportedProofs.Secp256k1Sign.WhoCopyX86_64
import ImportedProofs.Secp256k1Sign.WhoPrepareX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.Copy.X86_64

set_option maxRecDepth 42000
set_option maxHeartbeats 2400000

variable {s t u v : Cpu} {i k : Input} {j : Nat} {l : LinkLayout} {d : Party}

def PushClear (s : Cpu) (i : Input) :=
  ∀ p, held i p → ∀ b < 8, p ≠ s.regs.rsp - 64 + BitVec.ofNat 64 b

structure PartyCall (l : LinkLayout) (s : Cpu) (i : Input) (j : Nat) (d : Party) (u : Cpu) : Prop where
  stack : u.regs.rsp = s.regs.rsp - 64
  live : u.ms = none
  slot : u.regs.rbx = request i j
  state : u.regs.rbp = i.layout.state
  challenge : u.regs.r14 = i.layout.scratch.base + 688
  work : u.regs.r15 = i.layout.scratch.base
  pc : u.rip = target l s.rip d.edge
  back : continuation u = s.rip + BitVec.ofNat 64 (site d.edge + 5)
  dst : u.regs.rdi = (d.dst i).base
  src : u.regs.rsi = d.src i j
  len : u.regs.rdx = 32

theorem Active.enter_party (h : Active s i j u)
    (pos : u.rip = s.rip + BitVec.ofNat 64 (site d.edge))
    (dst : u.regs.rdi = (d.dst i).base)
    (src : u.regs.rsi = d.src i j) (len : u.regs.rdx = 32)
    (ok : canonical (target l s.rip d.edge) = true) (apart : PushClear s i) :
    let v := execute (block l (.call d.edge)) u
    PartyCall l s i j d v ∧ ∀ p, held i p → v.mem.read p = u.mem.read p := by
  have step : execute (block l (.call d.edge)) u = enter l d.edge s.rip u :=
    call_effect l d.edge s.rip u h.live pos ok
  dsimp only
  rw [step]
  have sp : u.regs.get .rsp - 8#64 = s.regs.rsp - 64 := by
    rw [show u.regs.get .rsp = _ from h.stack,BitVec.sub_sub]
    rfl
  refine ⟨⟨sp,h.live,h.slot,h.state,h.challenge,h.work,rfl,
    Crypto.X86_64.read64_write64 _ _ _,dst,src,len⟩,?_⟩
  intro p hit
  change (u.mem.writeSize .q (u.regs.get .rsp - 8#64) _).read p = _
  rw [sp,Mem.writeSize,Discv5.Bucket.X86_64.writeN_outside]
  exact apart p hit

theorem Active.local_id (h : Active s i j v) (pc : v.rip = s.rip + 110) (valid : canonical (target l s.rip .copyLocal) = true)
    (apart : PushClear s i) :
    PartyCall l s i j .initiator (invokeSite l .copyLocal v) ∧
    ∀ p, held i p → (invokeSite l .copyLocal v).mem.read p = v.mem.read p := by
  obtain ⟨pos,live,_,mem,sp,work,slot,state,ch,a,b,c⟩ := prepare_copy_local v h.live
  rw [invokeSite,copy_local_decoded]
  generalize execute copyLocalArgs v = z at *
  have active : Active s i j z :=
    ⟨sp.trans h.stack,live,slot.trans h.slot,state.trans h.state,
      ch.trans h.challenge,work.trans h.work⟩
  rw [show v.regs.get .r15 = _ from h.work] at a
  rw [show v.regs.get .rbp = _ from h.state] at b
  have ip : z.rip = s.rip + 126 := by rw [pos,pc,BitVec.add_assoc]; rfl
  have e := active.enter_party (l := l) (d := .initiator) ip a b c valid apart
  exact ⟨e.1,fun p hit => (e.2 p hit).trans (by rw [mem])⟩

theorem Active.remote_id (h : Active s i j v) (pc : v.rip = s.rip + 131)
    (cursor : v.regs.rax = (localArea i).base + 32) (valid : canonical (target l s.rip .copyRemote) = true)
    (apart : PushClear s i) :
    PartyCall l s i j .recipient (invokeSite l .copyRemote v) ∧
    ∀ p, held i p → (invokeSite l .copyRemote v).mem.read p = v.mem.read p := by
  obtain ⟨pos,live,_,mem,sp,work,slot,state,ch,a,b,c⟩ := prepare_copy_remote v h.live
  rw [invokeSite,copy_remote_decoded]
  generalize execute copyRemoteArgs v = z at *
  have active : Active s i j z :=
    ⟨sp.trans h.stack,live,slot.trans h.slot,state.trans h.state,
      ch.trans h.challenge,work.trans h.work⟩
  have dst : z.regs.get .rdi = (remoteArea i).base := by
    rw [a,remote_offset i j]
    exact cursor
  have ip : z.rip = s.rip + 142 := by rw [pos,pc,BitVec.add_assoc]; rfl
  have e := active.enter_party (l := l) (d := .recipient) ip dst (b.trans h.slot) c valid apart
  exact ⟨e.1,fun p hit => (e.2 p hit).trans (by rw [mem])⟩

theorem PartyCall.same (a : PartyCall l s i j d u) (b : PartyCall l t k j d v)
    (pc : s.rip = t.rip) (sp : s.regs.rsp = t.regs.rsp) (pub : SearchPublic i k) : PublicEq u v := by
  obtain ⟨dst,src⟩ := d.same pub j
  exact ⟨by rw [a.pc,b.pc,pc],by rw [a.dst,b.dst,dst],by rw [a.src,b.src,src],
    by rw [a.len,b.len],by rw [a.stack,b.stack,sp],by rw [a.back,b.back,pc]⟩

theorem PartyCall.leave {g tr} (h : PartyCall l s i j d u) (a : Loan i j)
    (entry : Entry g u) (run : Completed u v tr) :
    Active s i j v ∧ v.rip = s.rip + BitVec.ofNat 64 (site d.edge + 5) ∧
    v.regs.rax = (d.dst i).base + 32 ∧
    Move i (byteView u.mem) (byteView v.mem) (d.dst i) (d.src i j) := by
  have abi := _root_.X86_64.discv5_copy.equal.abi g u v tr entry run
  have copied := copy_effect entry run (n := 32) (by rw [h.len]; rfl)
  rw [h.dst,h.src] at copied
  have pointer := (_root_.X86_64.discv5_copy.equal.reference g u v tr entry run).2
  rw [h.dst,h.len] at pointer
  refine ⟨⟨?_,(congrArg Cpu.ms abi.1).trans entry.live,
    (congrArg (fun t : Cpu => t.regs.rbx) abi.1).trans h.slot,
    (congrArg (fun t : Cpu => t.regs.rbp) abi.1).trans h.state,
    (congrArg (fun t : Cpu => t.regs.r14) abi.1).trans h.challenge,
    (congrArg (fun t : Cpu => t.regs.r15) abi.1).trans h.work⟩,run.2.trans h.back,pointer,?_⟩
  · apply abi.2.1.trans
    rw [h.stack]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl
  · apply d.direct a
    exact copied

end Discv5.OnWhoareyou.X86_64
