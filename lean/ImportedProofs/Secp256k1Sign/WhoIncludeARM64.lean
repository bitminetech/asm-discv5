import ImportedProofs.Secp256k1Sign.WhoInclude
import ImportedProofs.Secp256k1Sign.WhoCompareARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Copy.ARM64

set_option maxRecDepth 42000
set_option maxHeartbeats 2400000

variable {s t u v : State} {i k : Input} {j : Nat} {l : LinkLayout}


structure RecordCopy (l : LinkLayout) (s : State) (i : Input) (j : Nat) (u : State) : Prop
    extends Sending s i j u where
  pc : u.pc = target l s.pc .copyRecord
  back : continuation u = s.pc + 420
  dst : destination u = (recordTarget i).base
  src : source u = (i.layout.state + 192)
  len : size u = recordSize i

theorem Sending.copy_record {pt keys sig} (h : Sending s i j v)
    (valid : i.layout.Valid i.send) (input : i.Valid)
    (data : Comparing i pt keys sig v.mem)
    (ip : v.pc = s.pc + 400)
    (read : v.mem.canRead (v.readReg64 .x20 + 184) 8 = true)
    (write : v.mem.canWrite (v.readReg64 .x21 + 216) 8 = true) (l : LinkLayout) :
    RecordCopy l s i j (invokeSite l .copyRecord v) ∧
    ∀ p, held i p → (invokeSite l .copyRecord v).mem.read8 p = (markedRecord i v.mem).read8 p := by
  obtain ⟨pc,live,mem,sp,work,slot,state,_,header,ch,a,b,c⟩ := prepare_copy_record v read write
  have len := (data.state.record_data valid input).1
  rw [h.header] at a mem
  rw [h.state] at b c mem
  rw [len] at c
  have pos : (runDecoded copyRecordArgs v).pc = s.pc + 416 := by rw [pc,ip,BitVec.add_assoc]; rfl
  have call : runDecoded (block l (.call .copyRecord)) (runDecoded copyRecordArgs v) =
      ((runDecoded copyRecordArgs v).writeReg64 .lr ((runDecoded copyRecordArgs v).pc + 4)).setPC
        (target l s.pc .copyRecord) :=
    call_effect l .copyRecord s.pc _ pos
  rw [invokeSite,copy_record_decoded,call]
  generalize runDecoded copyRecordArgs v = z at *
  refine ⟨⟨⟨sp.trans h.stack,live.trans h.live,slot.trans h.slot,state.trans h.state,
    work.trans h.work,header.trans h.header,ch.trans h.chosen⟩,
    rfl,?_,a,b,?_⟩,?_⟩
  · change z.pc + 4 = s.pc + 420
    rw [pos,BitVec.add_assoc]; rfl
  · change (z.readReg64 .x2).toNat = recordSize i
    rw [c]; rfl
  · intro p _
    exact congrArg (fun m : Memory => m.read8 p) mem

theorem RecordCopy.same (a : RecordCopy l s i j u) (b : RecordCopy l t k j v)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (pub : SearchPublic i k)
    (length : recordSize i = recordSize k) : PublicEq u v := by
  obtain ⟨dst,_⟩ := pub.record length
  exact ⟨by rw [a.pc,b.pc,pc],by rw [a.dst,b.dst,dst],by rw [a.src,b.src,pub.state],
    by rw [a.len,b.len,length],by rw [a.stack,b.stack,sp],by rw [a.back,b.back,pc]⟩theorem RecordCopy.leave {tr} (h : RecordCopy l s i j u)
    (entry : Entry u) (run : Completed u v tr) :
    Sending s i j v ∧ v.pc = s.pc + 420 ∧
    Copied id u.mem.read8 v.mem.read8
      (recordTarget i).base (i.layout.state + 192) (recordSize i) := by
  have abi := _root_.ARM64.discv5_copy.equal.abi u v tr entry run
  have keep (r : BitVec 5) (lo : 18 ≤ r.toNat) : v.regs.read r = u.regs.read r := by
    have eq := congrArg (fun t : State => t.regs.read r) abi.2
    have a : r ≠ 0#5 := by intro e; subst r; contradiction
    have b : r ≠ 1#5 := by intro e; subst r; contradiction
    have c : r ≠ 2#5 := by intro e; subst r; contradiction
    have f : r ≠ 3#5 := by intro e; subst r; contradiction
    simpa [Copy.ARM64.kept,Arm64.RegFile.read,a,b,c,f] using eq
  have copied := copy_effect entry run h.len
  rw [h.dst,h.src] at copied
  exact ⟨⟨(congrArg State.sp abi.2).trans h.stack,run.2.2,(keep 19 (by decide)).trans h.slot,
    (keep 20 (by decide)).trans h.state,
    (keep 28 (by decide)).trans h.work,(keep 21 (by decide)).trans h.header,
    (keep 22 (by decide)).trans h.chosen⟩,abi.1.trans h.back,copied⟩

end Discv5.OnWhoareyou.ARM64
