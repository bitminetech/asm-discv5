import ImportedProofs.Discv5PacketEncode.RISCV64Record
import Proofs.Discv5PacketEncodeRISCV64Protocol
import ImportedProofs.Discv5PacketEncode.RISCV64FieldRun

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

theorem record_copy (proof : Equal Copy.RISCV64.requirements) (valid : l.Valid i) (use : l.recordUsed i)
    (region : ∀ t, Setup s t → Ready linked p t base stop)
    (read : ∀ t, Setup s t → ∀ n : Nat, n = 208 ∨ n = 216 →
      WordRead p t (l.head + BitVec.ofNat 64 n))
    (pc : s.regs.get? .PC = some (sitePC linked base 87))
    (header : s.regs.get? .x9 = some l.head)
    (dst : s.regs.get? .x10 = some l.recordDest)
    (source : InputBytes (ramView p s) l i)
    (ready : Ready linked p (recordArgs s base l.head (BitVec.ofNat 64 l.recordOffset) l.recordCount) base stop)
    (rights : CopyRights linked p base (recordArgs s base l.head (BitVec.ofNat 64 l.recordOffset) l.recordCount) (nativeRegion l.inputArea) (nativeRegion l.output) Transfer.copyRecord) :
    let q := recordArgs s base l.head (BitVec.ofNat 64 l.recordOffset) l.recordCount
    let u := copyStart linked base Transfer.copyRecord q
    BodyReplay linked base stop s (recordTrace linked s base l.head (BitVec.ofNat 64 l.recordOffset) ++ [(q,siteAt linked Transfer.copyRecord.site)]) u ∧
    ∃ t trace, CopyEffect (copyPlacement p) (copyPC base) u t trace ∧
      t.regs.get? .PC = some (sitePC linked base Transfer.copyRecord.resume) ∧
      ImageMapped (view p t) base (image linked) ∧
      t.regs.get? .x10 = some (l.recordDest + l.recordCount) ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧
      Bytes (ramView p t) (l.recordDest) i.record.data.toList := by
  let q := recordArgs s base l.head (BitVec.ofNat 64 l.recordOffset) l.recordCount
  obtain ⟨offset,length,_⟩ := source.record_words use
  rw [view_word] at offset length
  obtain ⟨path,next,mem,stack,loan,_⟩ :=
    record_contract valid use region read pc header dst offset length
  obtain ⟨dd,ss,nn,d,r,n,loan⟩ := loan
  have same : (ramView p q) = (ramView p s) := by unfold ramView view q;rw [mem]
  have data := Payload.record valid loan source use
  rw [← same] at data
  have held : CopyRights linked p base (q) (nativeRegion l.inputArea) (nativeRegion l.output) Transfer.copyRecord := rights
  obtain ⟨jump,t,trace,effect,resume,loaded,endPtr,sp,bytes⟩ :=
    payload_run (k := .copyRecord) proof ready next rfl held d r n data
  have size := BitVec.eq_of_toNat_eq (loan.size.trans (valid.recordSize use))
  rw [loan.destination,size] at endPtr
  rw [loan.destination] at bytes
  exact ⟨path.append jump,t,trace,effect,resume,loaded,endPtr,sp.trans stack,bytes⟩

theorem protocol_copy (proof : Equal Copy.RISCV64.requirements) (valid : l.Valid i)
    (region : ∀ t, Filling s t → Ready linked p t base stop)
    (start : s.regs.get? .PC = some (sitePC linked base 52))
    (dst : s.regs.get? .x10 = some (l.head+568#64))
    (literal : Crypto.Baseline.Region.Valid ⟨base + BitVec.ofNat 64 protocolOffset,6⟩)
    (apart : Crypto.Baseline.Region.Disjoint ⟨base + BitVec.ofNat 64 protocolOffset,6⟩ l.output)
    (bytes : Bytes (ramView p s) (base + BitVec.ofNat 64 protocolOffset) [100,105,115,99,118,53])
    (rights : CopyRights linked p base (protocolArgs s base) ⟨base + BitVec.ofNat 64 protocolOffset,6⟩ (nativeRegion l.output) Transfer.copyProtocol) :
    let q := protocolArgs s base
    let u := copyStart linked base Transfer.copyProtocol q
    BodyReplay linked base stop s (protocolTrace linked s base ++ [(q,siteAt linked Transfer.copyProtocol.site)]) u ∧
    ∃ t trace, CopyEffect (copyPlacement p) (copyPC base) u t trace ∧
      t.regs.get? .PC = some (sitePC linked base Transfer.copyProtocol.resume) ∧
      ImageMapped (view p t) base (image linked) ∧
      t.regs.get? .x10 = some (l.head + 574#64) ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧
      Bytes (ramView p t) (l.head+568#64) [100,105,115,99,118,53] := by
  let q := protocolArgs s base
  obtain ⟨path,next,d,r,n,fill⟩ := protocol_path region start
  have stack := fill.stack
  have mem : q.mem = s.mem := fill.same
  have same : (ramView p q) = (ramView p s) := by unfold ramView view;rw [mem]
  have data := Payload.literal valid _ literal apart bytes
  rw [← same] at data
  have held : CopyRights linked p base (q) ⟨base + BitVec.ofNat 64 protocolOffset,6⟩ (nativeRegion l.output) Transfer.copyProtocol := rights
  obtain ⟨jump,t,trace,effect,resume,loaded,endPtr,sp,written⟩ :=
    payload_run (k := .copyProtocol) proof (region _ fill) next rfl held (d.trans dst) r n data
  rw [BitVec.add_assoc] at endPtr
  exact ⟨path.append jump,t,trace,effect,resume,loaded,endPtr,sp.trans stack,written⟩

end Discv5.PacketEncode.RISCV64
