import ImportedProofs.Secp256k1Sign.WhoOffer
import ImportedProofs.Secp256k1Sign.WhoAuthenticateX86_64
import ImportedProofs.Secp256k1Sign.WhoCopyX86_64
import ImportedProofs.Secp256k1Sign.WhoInstallX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.Copy.X86_64

set_option maxRecDepth 42000
set_option maxHeartbeats 2400000

variable {s t u v : Cpu} {i k : Input} {j : Nat} {l : LinkLayout}


structure HeaderActive (s : Cpu) (i : Input) (j : Nat) (u : Cpu) : Prop extends Active s i j u where
  header : u.regs.r12 = i.layout.header.base

structure Pushed (s : Cpu) (i : Input) (j : Nat) (u : Cpu) : Prop where
  stack : u.regs.rsp = s.regs.rsp - 64
  live : u.ms = none
  slot : u.regs.rbx = request i j
  state : u.regs.rbp = i.layout.state
  challenge : u.regs.r14 = i.layout.scratch.base + 688
  work : u.regs.r15 = i.layout.scratch.base
  header : u.regs.r12 = i.layout.header.base

structure PointCopy (l : LinkLayout) (s : Cpu) (i : Input) (j : Nat) (u : Cpu) : Prop
    extends Pushed s i j u where
  pc : u.rip = target l s.rip .copyPoint
  back : continuation u = s.rip + 256
  dst : u.regs.rdi = (outgoingPoint i).base
  src : u.regs.rsi = (pointArea i).base
  len : u.regs.rdx = 33

structure InstallEntry (l : LinkLayout) (s : Cpu) (i : Input) (j : Nat) (u : Cpu) : Prop
    extends Pushed s i j u where
  pc : u.rip = target l s.rip .install
  back : continuation u = s.rip + 282
  args : PutArgs i j u

theorem HeaderActive.copy_point (h : HeaderActive s i j v) (ip : v.rip = s.rip + 231)
    (ok : canonical (target l s.rip .copyPoint) = true) (apart : PushClear s i) :
    PointCopy l s i j (invokeSite l .copyPoint v) ∧
    ∀ p, held i p → (byteView (invokeSite l .copyPoint v).mem).read8 p = (byteView v.mem).read8 p := by
  obtain ⟨pc,live,_,mem,sp,work,slot,state,ch,header,a,b,c⟩ := prepare_copy_point v h.live
  rw [show v.regs.get .r12 = _ from h.header,outgoing_base] at a
  rw [show v.regs.get .r15 = _ from h.work] at b
  have pos : (execute copyPointArgs v).rip = s.rip + 251 := by rw [pc,ip,BitVec.add_assoc]; rfl
  have call : execute (block l (.call .copyPoint)) (execute copyPointArgs v) =
      enter l .copyPoint s.rip (execute copyPointArgs v) :=
    call_effect l .copyPoint s.rip _ live pos ok
  rw [invokeSite,copy_point_decoded,call]
  generalize execute copyPointArgs v = z at *
  have st : z.regs.get .rsp - 8#64 = s.regs.rsp - 64 := by
    rw [sp,show v.regs.get .rsp = _ from h.stack,BitVec.sub_sub]; rfl
  refine ⟨⟨⟨st,live,slot.trans h.slot,state.trans h.state,ch.trans h.challenge,work.trans h.work,
    header.trans h.header⟩,rfl,Crypto.X86_64.read64_write64 _ _ _,a,b,c⟩,?_⟩
  intro p hit
  rw [byteView_read,byteView_read]
  change (z.mem.writeSize .q (z.regs.get .rsp - 8#64) _).read p = _
  rw [st,mem,Mem.writeSize,Discv5.Bucket.X86_64.writeN_outside]
  exact apart p hit

theorem HeaderActive.install (h : HeaderActive s i j v) (ip : v.rip = s.rip + 256)
    (ok : canonical (target l s.rip .install) = true) (apart : PushClear s i) :
    InstallEntry l s i j (invokeSite l .install v) ∧
    ∀ p, held i p → (byteView (invokeSite l .install v).mem).read8 p = (byteView v.mem).read8 p := by
  obtain ⟨pc,live,_,mem,sp,work,slot,state,ch,header,a,b,c,d,e⟩ := prepare_install v h.live
  rw [show v.regs.get .r15 = _ from h.work] at a d e
  rw [show v.regs.get .rbx = _ from h.slot] at b c
  have pos : (execute installArgs v).rip = s.rip + 277 := by rw [pc,ip,BitVec.add_assoc]; rfl
  have call : execute (block l (.call .install)) (execute installArgs v) =
      enter l .install s.rip (execute installArgs v) :=
    call_effect l .install s.rip _ live pos ok
  rw [invokeSite,install_decoded,call]
  generalize execute installArgs v = z at *
  have st : z.regs.get .rsp - 8#64 = s.regs.rsp - 64 := by
    rw [sp,show v.regs.get .rsp = _ from h.stack,BitVec.sub_sub]; rfl
  refine ⟨⟨⟨st,live,slot.trans h.slot,state.trans h.state,ch.trans h.challenge,work.trans h.work,
    header.trans h.header⟩,rfl,Crypto.X86_64.read64_write64 _ _ _,⟨a,b,c,d,e⟩⟩,?_⟩
  intro p hit
  rw [byteView_read,byteView_read]
  change (z.mem.writeSize .q (z.regs.get .rsp - 8#64) _).read p = _
  rw [st,mem,Mem.writeSize,Discv5.Bucket.X86_64.writeN_outside]
  exact apart p hit
theorem PointCopy.leave {g tr} (h : PointCopy l s i j u)
    (entry : Entry g u) (run : Completed u v tr) :
    HeaderActive s i j v ∧ v.rip = s.rip + 256 ∧
    Copied id (byteView u.mem).read8 (byteView v.mem).read8
      (outgoingPoint i).base (pointArea i).base 33 := by
  have abi := _root_.X86_64.discv5_copy.equal.abi g u v tr entry run
  have copied := copy_effect entry run (n := 33) (by rw [h.len]; rfl)
  rw [h.dst,h.src] at copied
  refine ⟨⟨⟨?_,(congrArg Cpu.ms abi.1).trans entry.live,
    (congrArg (fun t : Cpu => t.regs.rbx) abi.1).trans h.slot,
    (congrArg (fun t : Cpu => t.regs.rbp) abi.1).trans h.state,
    (congrArg (fun t : Cpu => t.regs.r14) abi.1).trans h.challenge,
    (congrArg (fun t : Cpu => t.regs.r15) abi.1).trans h.work⟩,
    (congrArg (fun t : Cpu => t.regs.r12) abi.1).trans h.header⟩,run.2.trans h.back,copied⟩
  · apply abi.2.1.trans
    rw [h.stack]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl

theorem PointCopy.offer {pt k sig tr g} (valid : i.layout.Valid i.send) (input : i.Valid)
    (w : waiting i = some j) (h : HeaderActive s i j u)
    (pc : u.rip = s.rip + 231)
    (cert : Certified i pt k sig (byteView u.mem))
    (pointOK : canonical (target l s.rip .copyPoint) = true)
    (putOK : canonical (target l s.rip .install) = true) (clear : PushClear s i)
    (entry : Entry g (invokeSite l .copyPoint u))
    (run : Completed (invokeSite l .copyPoint u) v tr) :
    InstallEntry l s i j (invokeSite l .install v) ∧
    Offer i j pt k sig (byteView (invokeSite l .install v).mem) := by
  obtain ⟨call,prior⟩ := h.copy_point pc pointOK clear
  obtain ⟨active,ip,moved⟩ := call.leave entry run
  obtain ⟨put,after⟩ := active.install ip putOK clear
  exact ⟨put,cert.offer valid input w (point_move valid moved (fun _ _ _ _ eq => eq) prior after)⟩

end Discv5.OnWhoareyou.X86_64
