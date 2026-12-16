import ImportedProofs.Discv5PacketEncode.X86_64Record
import Proofs.Discv5PacketEncodeX86_64Protocol
import ImportedProofs.Discv5PacketEncode.X86_64FieldRun

namespace Discv5.PacketEncode.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (read_write_word writeN_outside offset_in)
open Discv5.Copy.X86_64 (Grants)

set_option maxHeartbeats 2400000
set_option maxRecDepth 26000

variable {base : Val} {p : Children} {calls : CallWords} {s : Cpu}

open Crypto.X86_64 (byteView)

variable {l : Layout} {i : Input} {g : Grants}

theorem record_copy (proof : Equal Copy.X86_64.requirements) (valid : l.Valid i) (use : l.recordUsed i)
    (rel : Relocations base p calls) (start : Cursor base calls 81 s)
    (header : s.regs.rbx = l.head) (dst : s.regs.rax = l.recordDest)
    (source : InputBytes (byteView s.mem) l i)
    (rights : CopyRights base p g (s) (nativeRegion l.inputArea) (nativeRegion l.output) (sitePC base Transfer.copyRecord.resume)) :
    let q := recordArgs s l.head (BitVec.ofNat 64 l.recordOffset) l.recordCount
    let u := copyStart base p Transfer.copyRecord q
    Path base s (recordTrace s l.head (BitVec.ofNat 64 l.recordOffset) ++ [(q,⟨.call (.rel (Transfer.copyRecord.disp base p)),5⟩)]) u ∧
    ∃ t trace, CopyEffect g u t trace ∧
      Cursor base calls Transfer.copyRecord.resume t ∧
      t.regs.rax = l.recordDest + l.recordCount ∧ t.regs.rsp = s.regs.rsp ∧
      Bytes (byteView t.mem) (l.recordDest) i.record.data.toList := by
  let q := recordArgs s l.head (BitVec.ofNat 64 l.recordOffset) l.recordCount
  obtain ⟨offset,length,_⟩ := source.record_words use
  rw [← Crypto.X86_64.byteView_read64] at offset length
  obtain ⟨path,next,mem,stack,loan,_⟩ :=
    record_contract valid use rel start header dst offset length
  have same : (byteView q.mem) = (byteView s.mem) := by unfold q;rw [mem]
  have data := Payload.record valid loan source use
  rw [← same] at data
  have held : CopyRights base p g (q) (nativeRegion l.inputArea) (nativeRegion l.output) (sitePC base Transfer.copyRecord.resume) := ⟨rights.code,rights.direction,rights.target,rights.image,
      rights.fit,rights.child,rights.separate,rights.slot,
      rights.align,rights.childSafe,rights.codeSafe,rights.inputSafe,
      rights.outputSafe,rights.outside,rights.canonicalReturn,rights.returnExec,
      rights.exec,rights.read,rights.readStack,rights.write⟩
  obtain ⟨jump,t,trace,effect,resume,endPtr,sp,bytes⟩ :=
    payload_run (k := .copyRecord) proof rel next rfl held rfl rfl rfl data
  have size := BitVec.eq_of_toNat_eq (loan.size.trans (valid.recordSize use))
  rw [loan.destination,size] at endPtr
  rw [loan.destination] at bytes
  exact ⟨path.append jump,t,trace,effect,resume,endPtr,sp.trans stack,bytes⟩

theorem protocol_copy (proof : Equal Copy.X86_64.requirements) (valid : l.Valid i)
    (rel : Relocations base p calls) (start : Cursor base calls 45 s)
    (dst : s.regs.rax = l.head+568#64)
    (literal : Crypto.Baseline.Region.Valid ⟨base + BitVec.ofNat 64 protocolOffset,6⟩)
    (apart : Crypto.Baseline.Region.Disjoint ⟨base + BitVec.ofNat 64 protocolOffset,6⟩ l.output)
    (bytes : Bytes (byteView s.mem) (base + BitVec.ofNat 64 protocolOffset) [100,105,115,99,118,53])
    (rights : CopyRights base p g (s) ⟨base + BitVec.ofNat 64 protocolOffset,6⟩ (nativeRegion l.output) (sitePC base Transfer.copyProtocol.resume)) :
    let q := protocolArgs s
    let u := copyStart base p Transfer.copyProtocol q
    Path base s (protocolTrace s ++ [(q,⟨.call (.rel (Transfer.copyProtocol.disp base p)),5⟩)]) u ∧
    ∃ t trace, CopyEffect g u t trace ∧
      Cursor base calls Transfer.copyProtocol.resume t ∧
      t.regs.rax = l.head + 574#64 ∧ t.regs.rsp = s.regs.rsp ∧
      Bytes (byteView t.mem) (l.head+568#64) [100,105,115,99,118,53] := by
  let q := protocolArgs s
  obtain ⟨path,next,d,r,n,mem,stack⟩ := protocol_path rel start
  have same : (byteView q.mem) = (byteView s.mem) := by unfold q;rw [mem]
  have data := Payload.literal valid _ literal apart bytes
  rw [← same] at data
  have held : CopyRights base p g (q) ⟨base + BitVec.ofNat 64 protocolOffset,6⟩ (nativeRegion l.output) (sitePC base Transfer.copyProtocol.resume) := ⟨rights.code,rights.direction,rights.target,rights.image,
      rights.fit,rights.child,rights.separate,rights.slot,
      rights.align,rights.childSafe,rights.codeSafe,rights.inputSafe,
      rights.outputSafe,rights.outside,rights.canonicalReturn,rights.returnExec,
      rights.exec,rights.read,rights.readStack,rights.write⟩
  obtain ⟨jump,t,trace,effect,resume,endPtr,sp,written⟩ :=
    payload_run (k := .copyProtocol) proof rel next rfl held (d.trans dst) r n data
  rw [BitVec.add_assoc] at endPtr
  exact ⟨path.append jump,t,trace,effect,resume,endPtr,sp.trans stack,written⟩

end Discv5.PacketEncode.X86_64
