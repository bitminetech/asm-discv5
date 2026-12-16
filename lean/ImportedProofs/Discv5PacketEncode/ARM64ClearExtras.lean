import ImportedProofs.Discv5PacketEncode.ARM64DispatchKeep
import ImportedProofs.Discv5PacketEncode.ARM64Extras
import ImportedProofs.Discv5PacketEncode.ARM64ClearField

namespace Discv5.PacketEncode.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (read32_agrees offset_in)

set_option maxHeartbeats 2200000
set_option maxRecDepth 26000

variable {base : Addr} {p : Children} {calls : CallWords} {s : State}


variable {l : Layout} {i : Input}

variable {f : Discv5.PacketEncode.Frame} {text : Address → Prop} {xs : List UInt8}

theorem clear_record (proof : Equal Copy.ARM64.requirements) (w : Workspace l f i text) (use : l.recordUsed i)
    (rel : Relocations base p calls) (start : Cursor base calls 80 s)
    (header : s.readReg64 (.gpr 19) = l.head)
    (dst : s.readReg64 .x0 = l.recordDest)
    (read : ∀ n : Nat, n = 208 ∨ n = 216 → s.mem.canRead (l.head + BitVec.ofNat 64 n) 8 = true)
    (pos : 552 + xs.length = 722) (prior : ClearPrefix s.mem l i xs)
    (rights : CopyRights base p (s) (nativeRegion l.inputArea) (nativeRegion l.output)) :
    let q := recordArgs s l.head (BitVec.ofNat 64 l.recordOffset) l.recordCount
    let u := copyStart base p Transfer.copyRecord q
    Path base calls s (recordTrace s l.head (BitVec.ofNat 64 l.recordOffset) ++ [(q,.bl (Transfer.copyRecord.disp base p))]) u ∧
    ∃ t trace, CopyEffect u t trace ∧
      Cursor base calls Transfer.copyRecord.resume t ∧
      t.readReg64 .x0 = l.recordDest + l.recordCount ∧ t.sp = s.sp ∧
      Preserved s t ∧ BodyFrame l f text s.mem t.mem ∧
      ClearPrefix t.mem l i (xs ++ i.record.data.toList) := by
  obtain ⟨path,t,tr,effect,resume,endPtr,sp,copied⟩ :=
    record_copy proof w.valid use rel start header dst read prior.args.toInputBytes rights
  let q := recordArgs s l.head (BitVec.ofNat 64 l.recordOffset) l.recordCount
  obtain ⟨offset,length,_⟩ := prior.args.toInputBytes.record_words use
  obtain ⟨_,_,mem,stack,loan,_⟩ :=
    record_contract w.valid use rel start header dst read offset length
  have same : q.mem = s.mem := by unfold q;rw [mem]
  have valid := w.valid.record_loan use
  have fit : Region.Valid ⟨l.recordDest,l.recordCount.toNat⟩ := valid.dstValid
  have size := BitVec.eq_of_toNat_eq (loan.size.trans (w.valid.recordSize use))
  have keep := copy_frame (l := l) (f := f) (text := text) effect
    loan.destination size fit
  rw [same] at keep
  have body := keep.outside_stack w (fun b h => .inl (valid.dstInside b h).1)
  have setup : Preserved s q := record_keep l.head (BitVec.ofNat 64 l.recordOffset) l.recordCount
  have jump : Preserved q (copyStart base p Transfer.copyRecord q) := by
    unfold copyStart
    exact jump_keep _ _
  exact ⟨path,t,tr,effect,resume,endPtr,sp,(setup.trans jump).trans (copy_preserved effect),body,
    prior.append w pos
      (by have := use.2; omega : 722 + l.recordCount.toNat ≤ 1064) keep copied⟩

theorem clear_protocol (proof : Equal Copy.ARM64.requirements) (w : Workspace l f i text)
    (rel : Relocations base p calls) (start : Cursor base calls 48 s)
    (dst : s.readReg64 .x0 = l.head+568#64)
    (literal : Crypto.Baseline.Region.Valid ⟨base + protocolOffset,6⟩)
    (apart : Crypto.Baseline.Region.Disjoint ⟨base + protocolOffset,6⟩ l.output)
    (bytes : Bytes s.mem (base + protocolOffset) [100,105,115,99,118,53])
    (pos : 552 + xs.length = 568) (prior : ClearPrefix s.mem l i xs)
    (rights : CopyRights base p (s) ⟨base + protocolOffset,6⟩ (nativeRegion l.output)) :
    let q := protocolArgs s base
    let u := copyStart base p Transfer.copyProtocol q
    Path base calls s (protocolTrace s base ++ [(q,.bl (Transfer.copyProtocol.disp base p))]) u ∧
    ∃ t trace, CopyEffect u t trace ∧
      Cursor base calls Transfer.copyProtocol.resume t ∧
      t.readReg64 .x0 = l.head + 574#64 ∧ t.sp = s.sp ∧
      Preserved s t ∧ BodyFrame l f text s.mem t.mem ∧
      ClearPrefix t.mem l i (xs ++ [100,105,115,99,118,53]) := by
  obtain ⟨path,t,tr,effect,resume,endPtr,sp,copied⟩ :=
    protocol_copy proof w.valid rel start dst literal apart bytes rights
  let q := protocolArgs s base
  obtain ⟨_,_,d,_,n,mem,stack⟩ := protocol_path rel start
  have same : q.mem = s.mem := by unfold q;rw [mem]
  have sub := Segment.slice (off := 568) (count := 6) w.valid.header.1 (by simp [Layout.header])
  have fit : Region.Valid ⟨l.head + 568#64,(6#64).toNat⟩ := sub.1
  have keep := copy_frame (l := l) (f := f) (text := text) effect
    (d.trans dst) n fit
  rw [same] at keep
  have body := WriteFrame.clear_frame (off := 568) (count := 6) keep w (by decide) (by decide)
  have setup : Preserved s q := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have jump : Preserved q (copyStart base p Transfer.copyProtocol q) := by
    unfold copyStart
    exact jump_keep _ _
  exact ⟨path,t,tr,effect,resume,endPtr,sp,(setup.trans jump).trans (copy_preserved effect),body,
    prior.append w pos
      (by decide : 568 + 6 ≤ 1064) keep copied⟩

end Discv5.PacketEncode.ARM64
