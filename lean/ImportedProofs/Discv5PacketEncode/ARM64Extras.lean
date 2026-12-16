import ImportedProofs.Discv5PacketEncode.ARM64Record
import Proofs.Discv5PacketEncodeARM64Protocol
import ImportedProofs.Discv5PacketEncode.ARM64FieldRun

namespace Discv5.PacketEncode.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (read32_agrees offset_in)

set_option maxHeartbeats 2200000
set_option maxRecDepth 26000

variable {base : Addr} {p : Children} {calls : CallWords} {s : State}


variable {l : Layout} {i : Input}

theorem record_copy (proof : Equal Copy.ARM64.requirements) (valid : l.Valid i) (use : l.recordUsed i)
    (rel : Relocations base p calls) (start : Cursor base calls 80 s)
    (header : s.readReg64 (.gpr 19) = l.head)
    (dst : s.readReg64 .x0 = l.recordDest)
    (read : ∀ n : Nat, n = 208 ∨ n = 216 → s.mem.canRead (l.head + BitVec.ofNat 64 n) 8 = true)
    (source : InputBytes s.mem l i)
    (rights : CopyRights base p (s) (nativeRegion l.inputArea) (nativeRegion l.output)) :
    let q := recordArgs s l.head (BitVec.ofNat 64 l.recordOffset) l.recordCount
    let u := copyStart base p Transfer.copyRecord q
    Path base calls s (recordTrace s l.head (BitVec.ofNat 64 l.recordOffset) ++ [(q,.bl (Transfer.copyRecord.disp base p))]) u ∧
    ∃ t trace, CopyEffect u t trace ∧
      Cursor base calls Transfer.copyRecord.resume t ∧
      t.readReg64 .x0 = l.recordDest + l.recordCount ∧ t.sp = s.sp ∧
      Bytes t.mem (l.recordDest) i.record.data.toList := by
  let q := recordArgs s l.head (BitVec.ofNat 64 l.recordOffset) l.recordCount
  obtain ⟨offset,length,_⟩ := source.record_words use
  obtain ⟨path,next,mem,stack,loan,_⟩ :=
    record_contract valid use rel start header dst read offset length
  have same : q.mem = s.mem := by unfold q;rw [mem]
  have data := Payload.record valid loan source use
  rw [← same] at data
  have held : CopyRights base p (q) (nativeRegion l.inputArea) (nativeRegion l.output) := ⟨rights.code,rights.stack,rights.image,rights.fit,
      rights.separate,rights.child,rights.text,rights.read,
      rights.write⟩
  obtain ⟨jump,t,trace,effect,resume,endPtr,sp,bytes⟩ :=
    payload_run (k := .copyRecord) proof rel next rfl held rfl rfl rfl data
  have size := BitVec.eq_of_toNat_eq (loan.size.trans (valid.recordSize use))
  rw [loan.destination,size] at endPtr
  rw [loan.destination] at bytes
  exact ⟨path.append jump,t,trace,effect,resume,endPtr,sp.trans stack,bytes⟩

theorem protocol_copy (proof : Equal Copy.ARM64.requirements) (valid : l.Valid i)
    (rel : Relocations base p calls) (start : Cursor base calls 48 s)
    (dst : s.readReg64 .x0 = l.head+568#64)
    (literal : Crypto.Baseline.Region.Valid ⟨base + protocolOffset,6⟩)
    (apart : Crypto.Baseline.Region.Disjoint ⟨base + protocolOffset,6⟩ l.output)
    (bytes : Bytes s.mem (base + protocolOffset) [100,105,115,99,118,53])
    (rights : CopyRights base p (s) ⟨base + protocolOffset,6⟩ (nativeRegion l.output)) :
    let q := protocolArgs s base
    let u := copyStart base p Transfer.copyProtocol q
    Path base calls s (protocolTrace s base ++ [(q,.bl (Transfer.copyProtocol.disp base p))]) u ∧
    ∃ t trace, CopyEffect u t trace ∧
      Cursor base calls Transfer.copyProtocol.resume t ∧
      t.readReg64 .x0 = l.head + 574#64 ∧ t.sp = s.sp ∧
      Bytes t.mem (l.head+568#64) [100,105,115,99,118,53] := by
  let q := protocolArgs s base
  obtain ⟨path,next,d,r,n,mem,stack⟩ := protocol_path rel start
  have same : q.mem = s.mem := by unfold q;rw [mem]
  have data := Payload.literal valid _ literal apart bytes
  rw [← same] at data
  have held : CopyRights base p (q) ⟨base + protocolOffset,6⟩ (nativeRegion l.output) := ⟨rights.code,rights.stack,rights.image,rights.fit,
      rights.separate,rights.child,rights.text,rights.read,
      rights.write⟩
  obtain ⟨jump,t,trace,effect,resume,endPtr,sp,written⟩ :=
    payload_run (k := .copyProtocol) proof rel next rfl held (d.trans dst) r n data
  rw [BitVec.add_assoc] at endPtr
  exact ⟨path.append jump,t,trace,effect,resume,endPtr,sp.trans stack,written⟩

end Discv5.PacketEncode.ARM64
