import ImportedProofs.Discv5PacketEncode.RISCV64DispatchKeep
import ImportedProofs.Discv5PacketEncode.RISCV64Extras
import ImportedProofs.Discv5PacketEncode.RISCV64ClearField

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view advanceData)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.Copy.RISCV64 (pointer count sourcePointer)

set_option maxHeartbeats 2400000
set_option maxRecDepth 32000

variable {linked : LinkedImage} {base stop : Address} {p : Placement} {s : Machine}


variable {l : Layout} {i : Input}

variable {f : Discv5.PacketEncode.Frame} {text : Address → Prop} {xs : List UInt8}

theorem clear_record (proof : Equal Copy.RISCV64.requirements) (w : Workspace l f i text) (use : l.recordUsed i)
    (region : ∀ t, Setup s t → Ready linked p t base stop)
    (read : ∀ t, Setup s t → ∀ n : Nat, n = 208 ∨ n = 216 →
      WordRead p t (l.head + BitVec.ofNat 64 n))
    (pc : s.regs.get? .PC = some (sitePC linked base 87))
    (header : s.regs.get? .x9 = some l.head)
    (dst : s.regs.get? .x10 = some l.recordDest)
    (ready : Ready linked p (recordArgs s base l.head (BitVec.ofNat 64 l.recordOffset) l.recordCount) base stop)
    (inject : UniqueBacking p l f text)
    (pos : 552 + xs.length = 722) (prior : ClearPrefix (ramView p s) l i xs)
    (rights : CopyRights linked p base (recordArgs s base l.head (BitVec.ofNat 64 l.recordOffset) l.recordCount) (nativeRegion l.inputArea) (nativeRegion l.output) Transfer.copyRecord) :
    let q := recordArgs s base l.head (BitVec.ofNat 64 l.recordOffset) l.recordCount
    let u := copyStart linked base Transfer.copyRecord q
    BodyReplay linked base stop s (recordTrace linked s base l.head (BitVec.ofNat 64 l.recordOffset) ++ [(q,siteAt linked Transfer.copyRecord.site)]) u ∧
    ∃ t trace, CopyEffect (copyPlacement p) (copyPC base) u t trace ∧
      t.regs.get? .PC = some (sitePC linked base Transfer.copyRecord.resume) ∧
      ImageMapped (view p t) base (image linked) ∧
      t.regs.get? .x10 = some (l.recordDest + l.recordCount) ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧
      Preserved s t ∧ BodyFrame l f text (ramView p s) (ramView p t) ∧
      ClearPrefix (ramView p t) l i (xs ++ i.record.data.toList) := by
  obtain ⟨path,t,tr,effect,resume,img,endPtr,sp,copied⟩ :=
    record_copy proof w.valid use region read pc header dst prior.args.toInputBytes ready rights
  let q := recordArgs s base l.head (BitVec.ofNat 64 l.recordOffset) l.recordCount
  obtain ⟨offset,length,_⟩ := prior.args.toInputBytes.record_words use
  rw [view_word] at offset length
  obtain ⟨_,_,mem,stack,loan,_⟩ :=
    record_contract w.valid use region read pc header dst offset length
  obtain ⟨dd,_,nn,d,_,n,loan⟩ := loan
  have same : (ramView p q) = (ramView p s) := by unfold ramView view q;rw [mem]
  have valid := w.valid.record_loan use
  have fit : Region.Valid ⟨l.recordDest,l.recordCount.toNat⟩ := valid.dstValid
  have size := BitVec.eq_of_toNat_eq (loan.size.trans (w.valid.recordSize use))
  have addr : pointer q = l.recordDest := by
    unfold q
    rw [pointer,d,loan.destination]
    rfl
  have len : count q = l.recordCount := by
    unfold q
    rw [count,n,size]
    rfl
  have keep := copy_frame (base := base) (p := p) (s := q) effect addr len fit inject
    (fun b h => .inr (.inl ((valid.dstInside b h).2)))
  rw [same] at keep
  have body := keep.outside_stack w (fun b h => .inl (valid.dstInside b h).1)
  have setup : Preserved s q := record_keep (base := base) l.head (BitVec.ofNat 64 l.recordOffset) l.recordCount
  have jump : Preserved q (copyStart linked base Transfer.copyRecord q) := by
    unfold copyStart
    exact jump_keep _ _
  exact ⟨path,t,tr,effect,resume,img,endPtr,sp,(setup.trans jump).trans (copy_preserved effect),body,
    prior.append w pos
      (by have := use.2; omega : 722 + l.recordCount.toNat ≤ 1064) keep copied⟩

theorem clear_protocol (proof : Equal Copy.RISCV64.requirements) (w : Workspace l f i text)
    (region : ∀ t, Filling s t → Ready linked p t base stop)
    (start : s.regs.get? .PC = some (sitePC linked base 52))
    (dst : s.regs.get? .x10 = some (l.head+568#64))
    (literal : Crypto.Baseline.Region.Valid ⟨base + BitVec.ofNat 64 protocolOffset,6⟩)
    (apart : Crypto.Baseline.Region.Disjoint ⟨base + BitVec.ofNat 64 protocolOffset,6⟩ l.output)
    (bytes : Bytes (ramView p s) (base + BitVec.ofNat 64 protocolOffset) [100,105,115,99,118,53])
    (inject : UniqueBacking p l f text)
    (pos : 552 + xs.length = 568) (prior : ClearPrefix (ramView p s) l i xs)
    (rights : CopyRights linked p base (protocolArgs s base) ⟨base + BitVec.ofNat 64 protocolOffset,6⟩ (nativeRegion l.output) Transfer.copyProtocol) :
    let q := protocolArgs s base
    let u := copyStart linked base Transfer.copyProtocol q
    BodyReplay linked base stop s (protocolTrace linked s base ++ [(q,siteAt linked Transfer.copyProtocol.site)]) u ∧
    ∃ t trace, CopyEffect (copyPlacement p) (copyPC base) u t trace ∧
      t.regs.get? .PC = some (sitePC linked base Transfer.copyProtocol.resume) ∧
      ImageMapped (view p t) base (image linked) ∧
      t.regs.get? .x10 = some (l.head + 574#64) ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧
      Preserved s t ∧ BodyFrame l f text (ramView p s) (ramView p t) ∧
      ClearPrefix (ramView p t) l i (xs ++ [100,105,115,99,118,53]) := by
  obtain ⟨path,t,tr,effect,resume,img,endPtr,sp,copied⟩ :=
    protocol_copy proof w.valid region start dst literal apart bytes rights
  let q := protocolArgs s base
  obtain ⟨_,_,d,_,n,fill⟩ := protocol_path region start
  have stack := fill.stack
  have mem : q.mem = s.mem := fill.same
  have same : (ramView p q) = (ramView p s) := by unfold ramView view;rw [mem]
  have sub := Segment.slice (off := 568) (count := 6) w.valid.header.1 (by simp [Layout.header])
  have fit : Region.Valid ⟨l.head + 568#64,(6#64).toNat⟩ := sub.1
  have addr : pointer q = (l.head + 568#64) := by
    unfold q
    rw [pointer,d,dst]
    rfl
  have len : count q = 6#64 := by
    unfold q
    rw [count,n]
    rfl
  have keep := copy_frame (base := base) (p := p) (s := q) effect addr len fit inject
    (fun b h => .inr (.inl (sub.2 b h)))
  rw [same] at keep
  have body := WriteFrame.clear_frame (off := 568) (count := 6) keep w (by decide) (by decide)
  have setup : Preserved s q := fill.preserved
  have jump : Preserved q (copyStart linked base Transfer.copyProtocol q) := by
    unfold copyStart
    exact jump_keep _ _
  exact ⟨path,t,tr,effect,resume,img,endPtr,sp,(setup.trans jump).trans (copy_preserved effect),body,
    prior.append w pos
      (by decide : 568 + 6 ≤ 1064) keep copied⟩

end Discv5.PacketEncode.RISCV64
