import ImportedProofs.Secp256k1Sign.WhoSampleX86_64
namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.Copy.X86_64

set_option maxRecDepth 42000
set_option maxHeartbeats 2400000

variable {s t u v : Cpu} {i k : Input} {j : Nat} {l : LinkLayout}


structure SenderCopy (l : LinkLayout) (s : Cpu) (i : Input) (j : Nat) (u : Cpu) : Prop
    extends InCall s i j u where
  pc : u.rip = target l s.rip .copyId
  back : continuation u = s.rip + 338
  dst : u.regs.rdi = i.layout.outgoingId.base
  src : u.regs.rsi = i.layout.sourceId.base
  len : u.regs.rdx = 32

theorem Sending.copy_id (h : Sending s i j v) (ip : v.rip = s.rip + 319)
    (ok : canonical (target l s.rip .copyId) = true) (apart : PushClear s i) :
    SenderCopy l s i j (invokeSite l .copyId v) ∧
    ∀ p, held i p → (byteView (invokeSite l .copyId v).mem).read8 p = (byteView v.mem).read8 p := by
  obtain ⟨pc,live,_,mem,sp,work,slot,state,ch,header,a,b,c⟩ := prepare_copy_id v h.live
  rw [show v.regs.get .r12 = _ from h.header,show i.layout.header.base = i.layout.scratch.base + 1200 from rfl,BitVec.add_assoc] at a
  rw [show v.regs.get .rbp = _ from h.state] at b
  have pos : (execute copyIdArgs v).rip = s.rip + 333 := by rw [pc,ip,BitVec.add_assoc]; rfl
  have call : execute (block l (.call .copyId)) (execute copyIdArgs v) =
      enter l .copyId s.rip (execute copyIdArgs v) :=
    call_effect l .copyId s.rip _ live pos ok
  rw [invokeSite,copy_id_decoded,call]
  generalize execute copyIdArgs v = z at *
  have st : z.regs.get .rsp - 8#64 = s.regs.rsp - 64 := by
    rw [sp,show v.regs.get .rsp = _ from h.stack,BitVec.sub_sub]; rfl
  refine ⟨⟨⟨st,live,slot.trans h.slot,state.trans h.state,work.trans h.work,
    header.trans h.header,ch.trans h.chosen⟩,rfl,Crypto.X86_64.read64_write64 _ _ _,a,b,c⟩,?_⟩
  intro p hit
  rw [byteView_read,byteView_read]
  change (z.mem.writeSize .q (z.regs.get .rsp - 8#64) _).read p = _
  rw [st,mem,Mem.writeSize,Discv5.Bucket.X86_64.writeN_outside]
  exact apart p hit

theorem SenderCopy.leave {g tr} (h : SenderCopy l s i j u)
    (entry : Entry g u) (run : Completed u v tr) :
    Sending s i j v ∧ v.rip = s.rip + 338 ∧
    Copied id (byteView u.mem).read8 (byteView v.mem).read8
      i.layout.outgoingId.base i.layout.sourceId.base 32 := by
  have abi := _root_.X86_64.discv5_copy.equal.abi g u v tr entry run
  have copied := copy_effect entry run (n := 32) (by rw [h.len]; rfl)
  rw [h.dst,h.src] at copied
  refine ⟨⟨?_,(congrArg Cpu.ms abi.1).trans entry.live,
    (congrArg (fun t : Cpu => t.regs.rbx) abi.1).trans h.slot,
    (congrArg (fun t : Cpu => t.regs.rbp) abi.1).trans h.state,
    (congrArg (fun t : Cpu => t.regs.r15) abi.1).trans h.work,
    (congrArg (fun t : Cpu => t.regs.r12) abi.1).trans h.header,
    (congrArg (fun t : Cpu => t.regs.r13) abi.1).trans h.chosen⟩,run.2.trans h.back,copied⟩
  · apply abi.2.1.trans
    rw [h.stack]
    simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
    rfl

end Discv5.OnWhoareyou.X86_64
