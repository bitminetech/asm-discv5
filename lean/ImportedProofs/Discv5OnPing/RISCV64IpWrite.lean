import ImportedProofs.Discv5OnPing.RISCV64Address

noncomputable section

namespace Discv5.OnPing.RISCV64
open SendMessage (Layout Input Word)
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}

theorem bytes_effect {xs} (checked : Equal RLPBytes.RISCV64.requirements)
    (h : BytesArgs p l r s) (grant : Slice l code (mid r) r.ipBytes)
    (g : Space l i r code) (distinct : Reply.RISCV64.Unique p l (loan l code))
    (entry : RLPBytes.RISCV64.Entry (ReqidOut.RISCV64.layout p) s (childPC base .bytes))
    (run : RLPBytes.RISCV64.Completed (ReqidOut.RISCV64.layout p) (childPC base .bytes) s t xs) :
    t.regs.get? .x10 = some (atField l ((mid r) ++ r.ipBytes).length) ∧
    Appended l code (mid r) r.ipBytes (ramView p s) (ramView p t) := by
  have safe := checked.memorySafety (ReqidOut.RISCV64.layout p) s (childPC base .bytes) t xs entry run
  obtain ⟨bytes,encoded,written,result⟩ := checked.reference (ReqidOut.RISCV64.layout p) s (childPC base .bytes) t xs entry run
  rw [h.bytes,RLPBytes.ethlib_equivalent _ (by rw [address_length]; split <;> decide)] at encoded
  have eq : r.ipBytes = bytes := Except.ok.inj encoded
  subst bytes
  rw [h.ptr] at result written
  refine ⟨?_,?_,?_⟩
  · rw [← advance]
    exact result
  · exact read_bytes_write g grant distinct (s := s) written
  · intro q area _ miss
    have unchanged := safe.2.1 (p.physical q).toNat (by
      rintro ⟨j,hj,eq⟩
      rw [h.output] at hj
      rw [h.ptr] at eq
      have hit := grant.byte j hj
      have same := distinct q _ area (grant.area g hit) (BitVec.eq_of_toNat_eq eq)
      exact miss (same.symm ▸ hit))
    exact congrArg (fun z : Option (BitVec 8) => z.getD 0) unchanged

end Discv5.OnPing.RISCV64
