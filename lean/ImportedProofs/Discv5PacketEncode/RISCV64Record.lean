import ImportedProofs.Discv5PacketEncode.RecordLoan
import Proofs.Discv5PacketEncodeRISCV64Record

namespace Discv5.PacketEncode.RISCV64

set_option maxRecDepth 26000
set_option maxHeartbeats 2000000

open LeanRV64D Discv5.RISCV64.LinuxRAM
open Discv5.Baseline (Address)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)

theorem record_contract {l : Layout} {i : Input} (valid : l.Valid i) (use : l.recordUsed i)
    {base stop : Address} {linked : LinkedImage} {s : Machine} {p : Placement}
    (region : ∀ t, Setup s t → Ready linked p t base stop)
    (read : ∀ t, Setup s t → ∀ n : Nat, n = 208 ∨ n = 216 →
      WordRead p t (l.head + BitVec.ofNat 64 n))
    (pc : s.regs.get? .PC = some (sitePC linked base 87))
    (header : s.regs.get? .x9 = some l.head)
    (dst : s.regs.get? .x10 = some l.recordDest)
    (offset : mappedBytes (view p s) (l.head+208#64) 8 = BitVec.ofNat 64 l.recordOffset)
    (length : mappedBytes (view p s) (l.head+216#64) 8 = l.recordCount) :
    let off := BitVec.ofNat 64 l.recordOffset
    let t := recordArgs s base l.head off l.recordCount
    BodyReplay linked base stop s (recordTrace linked s base l.head off) t ∧
    t.regs.get? .PC = some (sitePC linked base 91) ∧
    t.mem = s.mem ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧
    (∃ dest source size, t.regs.get? .x10 = some dest ∧ t.regs.get? .x11 = some source ∧
      t.regs.get? .x12 = some size ∧ l.RecordLoan i dest source size) ∧
    (∃ a, authdata i = .ok a ∧ (clear i a).size = 170 + i.record.size ∧
      (clear i a).data.toList.drop 170 = i.record.data.toList) := by
  obtain ⟨path,next⟩ := record_path region
    (fun t h => read t h 208 (.inl rfl)) (fun t h => read t h 216 (.inr rfl)) pc header offset length
  obtain ⟨d,src,size,sp,mem⟩ := record_abi s base l.head (BitVec.ofNat 64 l.recordOffset) l.recordCount
  refine ⟨path,next,mem,sp,?_,valid.record_suffix use⟩
  exact ⟨_,_,_,d.trans dst,src,size,valid.record_loan use⟩

end Discv5.PacketEncode.RISCV64
