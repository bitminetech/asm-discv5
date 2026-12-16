import ImportedProofs.Discv5PacketEncode.RecordLoan
import Proofs.Discv5PacketEncodeARM64Record

namespace Discv5.PacketEncode.ARM64

set_option maxRecDepth 26000
set_option maxHeartbeats 2000000

open Arm64
theorem record_contract {l : Layout} {i : Input} (valid : l.Valid i) (use : l.recordUsed i)
    {base : Addr} {p : Children} {calls : CallWords} {s : State}
    (rel : Relocations base p calls) (start : Cursor base calls 80 s)
    (header : s.readReg64 (.gpr 19) = l.head)
    (dst : s.readReg64 .x0 = l.recordDest)
    (read : ∀ n : Nat, n = 208 ∨ n = 216 → s.mem.canRead (l.head + BitVec.ofNat 64 n) 8 = true)
    (offset : s.mem.read64 (l.head + 208#64) = BitVec.ofNat 64 l.recordOffset)
    (length : s.mem.read64 (l.head + 216#64) = l.recordCount) :
    let off := BitVec.ofNat 64 l.recordOffset
    let t := recordArgs s l.head off l.recordCount
    Path base calls s (recordTrace s l.head off) t ∧ Cursor base calls 84 t ∧
    t.mem = s.mem ∧ t.sp = s.sp ∧
    l.RecordLoan i (t.readReg64 .x0) (t.readReg64 .x1) (t.readReg64 .x2) ∧
    (∃ a, authdata i = .ok a ∧ (clear i a).size = 170 + i.record.size ∧
      (clear i a).data.toList.drop 170 = i.record.data.toList) := by
  obtain ⟨path,next⟩ := record_path rel start header (read 208 (.inl rfl)) (read 216 (.inr rfl)) offset length
  obtain ⟨d,src,size,sp,mem⟩ := record_abi s l.head (BitVec.ofNat 64 l.recordOffset) l.recordCount
  refine ⟨path,next,mem,sp,?_,valid.record_suffix use⟩
  rw [d,dst,src,size]
  exact valid.record_loan use

end Discv5.PacketEncode.ARM64
