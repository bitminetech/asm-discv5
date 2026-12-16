import ImportedProofs.Discv5PacketEncode.X86_64DispatchKeep
import ImportedProofs.Discv5PacketEncode.X86_64Extras
import ImportedProofs.Discv5PacketEncode.X86_64ClearField

namespace Discv5.PacketEncode.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (read_write_word writeN_outside offset_in)
open Discv5.Copy.X86_64 (Grants)

set_option maxHeartbeats 2400000
set_option maxRecDepth 26000

variable {base : Val} {p : Children} {calls : CallWords} {s : Cpu}

open Crypto.X86_64 (byteView)

variable {l : Layout} {i : Input} {g : Grants}

variable {f : Discv5.PacketEncode.Frame} {text : Address → Prop} {xs : List UInt8}

theorem clear_record (proof : Equal Copy.X86_64.requirements) (w : Workspace l f i text) (use : l.recordUsed i)
    (rel : Relocations base p calls) (start : Cursor base calls 81 s)
    (header : s.regs.rbx = l.head) (dst : s.regs.rax = l.recordDest)
    (arch : f.isa = .x86_64) (sp0 : s.regs.rsp = f.workingSP)
    (pos : 552 + xs.length = 722) (prior : ClearPrefix (byteView s.mem) l i xs)
    (rights : CopyRights base p g (s) (nativeRegion l.inputArea) (nativeRegion l.output) (sitePC base Transfer.copyRecord.resume)) :
    let q := recordArgs s l.head (BitVec.ofNat 64 l.recordOffset) l.recordCount
    let u := copyStart base p Transfer.copyRecord q
    Path base s (recordTrace s l.head (BitVec.ofNat 64 l.recordOffset) ++ [(q,⟨.call (.rel (Transfer.copyRecord.disp base p)),5⟩)]) u ∧
    ∃ t trace, CopyEffect g u t trace ∧
      Cursor base calls Transfer.copyRecord.resume t ∧
      t.regs.rax = l.recordDest + l.recordCount ∧ t.regs.rsp = s.regs.rsp ∧
      Preserved s t ∧ BodyFrame l f text (byteView s.mem) (byteView t.mem) ∧
      ClearPrefix (byteView t.mem) l i (xs ++ i.record.data.toList) := by
  obtain ⟨path,t,tr,effect,resume,endPtr,sp,copied⟩ :=
    record_copy proof w.valid use rel start header dst prior.args.toInputBytes rights
  let q := recordArgs s l.head (BitVec.ofNat 64 l.recordOffset) l.recordCount
  obtain ⟨offset,length,_⟩ := prior.args.toInputBytes.record_words use
  rw [← Crypto.X86_64.byteView_read64] at offset length
  obtain ⟨_,_,mem,stack,loan,_⟩ :=
    record_contract w.valid use rel start header dst offset length
  have same : (byteView q.mem) = (byteView s.mem) := by unfold q;rw [mem]
  have valid := w.valid.record_loan use
  have fit : Region.Valid ⟨l.recordDest,l.recordCount.toNat⟩ := valid.dstValid
  have size := BitVec.eq_of_toNat_eq (loan.size.trans (w.valid.recordSize use))
  have keep := copy_frame (l := l) (f := f) (text := text) effect
    loan.destination size fit w.stack arch (stack.trans sp0)
  rw [same] at keep
  have body := keep.outside_stack w (fun b h => .inl (valid.dstInside b h).1)
  have setup : Preserved s q := record_keep l.head (BitVec.ofNat 64 l.recordOffset) l.recordCount
  have jump : Preserved q (copyStart base p Transfer.copyRecord q) := by
    unfold copyStart
    exact jump_keep _ _
  exact ⟨path,t,tr,effect,resume,endPtr,sp,(setup.trans jump).trans (copy_preserved effect),body,
    prior.append w pos
      (by have := use.2; omega : 722 + l.recordCount.toNat ≤ 1064) keep copied⟩

theorem clear_protocol (proof : Equal Copy.X86_64.requirements) (w : Workspace l f i text)
    (rel : Relocations base p calls) (start : Cursor base calls 45 s)
    (dst : s.regs.rax = l.head+568#64)
    (literal : Crypto.Baseline.Region.Valid ⟨base + BitVec.ofNat 64 protocolOffset,6⟩)
    (apart : Crypto.Baseline.Region.Disjoint ⟨base + BitVec.ofNat 64 protocolOffset,6⟩ l.output)
    (bytes : Bytes (byteView s.mem) (base + BitVec.ofNat 64 protocolOffset) [100,105,115,99,118,53])
    (arch : f.isa = .x86_64) (sp0 : s.regs.rsp = f.workingSP)
    (pos : 552 + xs.length = 568) (prior : ClearPrefix (byteView s.mem) l i xs)
    (rights : CopyRights base p g (s) ⟨base + BitVec.ofNat 64 protocolOffset,6⟩ (nativeRegion l.output) (sitePC base Transfer.copyProtocol.resume)) :
    let q := protocolArgs s
    let u := copyStart base p Transfer.copyProtocol q
    Path base s (protocolTrace s ++ [(q,⟨.call (.rel (Transfer.copyProtocol.disp base p)),5⟩)]) u ∧
    ∃ t trace, CopyEffect g u t trace ∧
      Cursor base calls Transfer.copyProtocol.resume t ∧
      t.regs.rax = l.head + 574#64 ∧ t.regs.rsp = s.regs.rsp ∧
      Preserved s t ∧ BodyFrame l f text (byteView s.mem) (byteView t.mem) ∧
      ClearPrefix (byteView t.mem) l i (xs ++ [100,105,115,99,118,53]) := by
  obtain ⟨path,t,tr,effect,resume,endPtr,sp,copied⟩ :=
    protocol_copy proof w.valid rel start dst literal apart bytes rights
  let q := protocolArgs s
  obtain ⟨_,_,d,_,n,mem,stack⟩ := protocol_path rel start
  have same : (byteView q.mem) = (byteView s.mem) := by unfold q;rw [mem]
  have sub := Segment.slice (off := 568) (count := 6) w.valid.header.1 (by simp [Layout.header])
  have fit : Region.Valid ⟨l.head + 568#64,(6#64).toNat⟩ := sub.1
  have keep := copy_frame (l := l) (f := f) (text := text) effect
    (d.trans dst) n fit w.stack arch (stack.trans sp0)
  rw [same] at keep
  have body := WriteFrame.clear_frame (off := 568) (count := 6) keep w (by decide) (by decide)
  have setup : Preserved s q := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  have jump : Preserved q (copyStart base p Transfer.copyProtocol q) := by
    unfold copyStart
    exact jump_keep _ _
  exact ⟨path,t,tr,effect,resume,endPtr,sp,(setup.trans jump).trans (copy_preserved effect),body,
    prior.append w pos
      (by decide : 568 + 6 ≤ 1064) keep copied⟩

end Discv5.PacketEncode.X86_64
