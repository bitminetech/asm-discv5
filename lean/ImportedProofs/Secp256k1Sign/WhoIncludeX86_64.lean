import ImportedProofs.Secp256k1Sign.WhoInclude
import ImportedProofs.Secp256k1Sign.WhoCompareX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read byteView_write64 byteView_read64)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.Copy.X86_64

set_option maxRecDepth 42000
set_option maxHeartbeats 2400000

variable {s t u v : Cpu} {i k : Input} {j : Nat} {l : LinkLayout}


structure RecordCopy (l : LinkLayout) (s : Cpu) (i : Input) (j : Nat) (u : Cpu) : Prop
    extends InCall s i j u where
  pc : u.rip = target l s.rip .copyRecord
  back : continuation u = s.rip + 455
  dst : u.regs.rdi = (recordTarget i).base
  src : u.regs.rsi = (i.layout.state + 192)
  len : u.regs.rdx = recordLength i

theorem Sending.copy_record {pt keys sig} (h : Sending s i j v)
    (valid : i.layout.Valid i.send) (input : i.Valid)
    (data : Comparing i pt keys sig (byteView v.mem))
    (ip : v.rip = s.rip + 420)
    (ok : canonical (target l s.rip .copyRecord) = true) (apart : PushClear s i) :
    RecordCopy l s i j (invokeSite l .copyRecord v) ∧
    ∀ p, held i p → (byteView (invokeSite l .copyRecord v).mem).read8 p = (markedRecord i (byteView v.mem)).read8 p := by
  obtain ⟨pc,live,_,mem,sp,work,slot,state,_,header,ch,a,b,c⟩ := prepare_copy_record v h.live
  have len := (data.state.record_data valid input).1
  rw [show v.regs.get .r12 = _ from h.header] at a mem
  rw [show v.regs.get .rbp = _ from h.state] at b c mem
  rw [byteView_read64,len] at c
  have pos : (execute copyRecordArgs v).rip = s.rip + 450 := by rw [pc,ip,BitVec.add_assoc]; rfl
  have call : execute (block l (.call .copyRecord)) (execute copyRecordArgs v) =
      enter l .copyRecord s.rip (execute copyRecordArgs v) :=
    call_effect l .copyRecord s.rip _ live pos ok
  rw [invokeSite,copy_record_decoded,call]
  generalize execute copyRecordArgs v = z at *
  have st : z.regs.get .rsp - 8#64 = s.regs.rsp - 64 := by
    rw [sp,show v.regs.get .rsp = _ from h.stack,BitVec.sub_sub]; rfl
  refine ⟨⟨⟨st,live,slot.trans h.slot,state.trans h.state,work.trans h.work,
    header.trans h.header,ch.trans h.chosen⟩,rfl,Crypto.X86_64.read64_write64 _ _ _,a,b,c⟩,?_⟩
  intro p hit
  have keep : byteView z.mem = markedRecord i (byteView v.mem) := by
    rw [mem,byteView_write64,byteView_read64]
    rfl
  rw [← keep,byteView_read,byteView_read]
  change (z.mem.writeSize .q (z.regs.get .rsp - 8#64) _).read p = _
  rw [st,Mem.writeSize,Discv5.Bucket.X86_64.writeN_outside]
  exact apart p hit

theorem RecordCopy.same (a : RecordCopy l s i j u) (b : RecordCopy l t k j v)
    (pc : s.rip = t.rip) (sp : s.regs.rsp = t.regs.rsp) (pub : SearchPublic i k)
    (length : recordSize i = recordSize k) : PublicEq u v := by
  obtain ⟨dst,len⟩ := pub.record length
  exact ⟨by rw [a.pc,b.pc,pc],by rw [a.dst,b.dst,dst],by rw [a.src,b.src,pub.state],
    by rw [a.len,b.len,len],by rw [a.stack,b.stack,sp],by rw [a.back,b.back,pc]⟩theorem RecordCopy.leave {g tr} (h : RecordCopy l s i j u)
    (entry : Entry g u) (run : Completed u v tr) :
    Sending s i j v ∧ v.rip = s.rip + 455 ∧
    Copied id (byteView u.mem).read8 (byteView v.mem).read8
      (recordTarget i).base (i.layout.state + 192) (recordSize i) := by
  have abi := _root_.X86_64.discv5_copy.equal.abi g u v tr entry run
  have copied := copy_effect entry run (n := recordSize i) (by rw [h.len]; rfl)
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
