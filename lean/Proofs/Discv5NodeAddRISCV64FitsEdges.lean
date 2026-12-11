import Proofs.Discv5NodeAddRISCV64FitsPrologue
import Proofs.Discv5NodeAddRISCV64FitsCheckedReplay

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Access)
open Discv5.SetEndpoint.RISCV64 (decodeGPR)

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

theorem fits_address_at {site : Site} (member : site ∈ Discv5.IPFits.RISCV64.sites)
    {f : Address} {off : Nat} (bound : off ≤ 320)
    (equal : f + BitVec.ofNat 64 site.offset = f + BitVec.ofNat 64 off) : site.offset = off := by
  have geometry := Discv5.IPFits.RISCV64.geometry member
  have same := congrArg BitVec.toNat ((BitVec.add_right_inj _).mp equal)
  simpa only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show site.offset < 2^64 by omega),
    Nat.mod_eq_of_lt (show off < 2^64 by omega)] using same

theorem fits_nonlink_edge {site : Site}
    {s t : Machine} {f : Address}
    (flow : FitsInstructionPC site s t (f + BitVec.ofNat 64 site.offset)
      (f + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 site.encoding.width))
    (direct : (match site.scalar with | .JAL _ | .JALR _ => false | _ => true) = true) :
    ∃ off ∈ fitsSuccessors site, t.regs.get? .nextPC = some (f + BitVec.ofNat 64 off) := by
  have fall : f + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 site.encoding.width =
      f + BitVec.ofNat 64 (site.offset + site.encoding.width) := by
    rw [BitVec.add_assoc,BitVec.ofNat_add]
  unfold FitsInstructionPC at flow
  unfold fitsSuccessors
  cases op : site.scalar <;> rw [op] at flow direct <;> try contradiction
  case BTYPE data =>
    rcases data with ⟨imm,_,_,_⟩
    rcases flow with sequential | jump
    · exact ⟨site.offset + site.encoding.width, List.mem_cons_self,sequential.trans (congrArg some fall)⟩
    · refine ⟨(BitVec.ofNat 64 site.offset + imm.signExtend 64).toNat, List.mem_cons_of_mem _ List.mem_cons_self, jump.trans (congrArg some ?_)⟩
      rw [BitVec.add_assoc, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  all_goals exact ⟨_,List.mem_cons_self,flow.trans (congrArg some fall)⟩

theorem fits_depth_transition {site : Site} (member : site ∈ Discv5.IPFits.RISCV64.sites)
    {off : Nat} (next : off ∈ fitsSuccessors site) (s : Machine) (base : Address) :
    -(BitVec.ofNat 64 (144 + fitsRelativeDepth site.offset)) +
        fitsDelta base (Discv5.IPFits.RISCV64.observed s (childPC base .fits + BitVec.ofNat 64 site.offset) site) =
      -(BitVec.ofNat 64 (144 + fitsRelativeDepth off)) := by
  have motion := (fits_successor_depth member next).2.2
  rw [BitVec.ofNat_add,BitVec.ofNat_add,motion]
  rw [(fits_shape member).2.2.2.2,← fits_event_delta member s base]
  rw [← BitVec.add_assoc,BitVec.neg_add,BitVec.sub_add_cancel]

theorem fits_depth_bound (off : Nat) : 144 + fitsRelativeDepth off ≤ 256 := by
  unfold fitsRelativeDepth
  split <;> decide

end Discv5.NodeAdd.RISCV64
