import Proofs.Discv5OnMessagePacketRISCV64Steps

namespace Discv5.OnMessagePacket.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 40000
set_option maxHeartbeats 5000000

def mark (base : Address) (i : SiteIndex) := observe (sitePC base i) (siteAt i) 0

theorem advance_kept {s t : Machine} (h : Kept s t)
    (pc : Address) (r : Register) (v : RegisterType r) (allowed : volatile r = true) :
    Kept s (advanceData t pc r v) :=
  kept_put (kept_put (kept_put h .nextPC pc rfl) r v allowed) .PC pc rfl

theorem pc_add (base : Address) (i j : SiteIndex) (n : Address)
    (eq : BitVec.ofNat 64 (siteAt i).offset + n = BitVec.ofNat 64 (siteAt j).offset) :
    sitePC base i + n = sitePC base j := by
  rw [sitePC,sitePC,BitVec.add_assoc,eq]

theorem site_even {p : Placement} {s : Machine} {base stop : Address}
    (h : Ready p s base stop) (i : SiteIndex) : Sail.BitVec.access (sitePC base i) 0 = 0#1 := by
  apply halfword_aligned_of_toNat
  obtain ⟨⟨even, fit⟩,_⟩ := image_site (site_mem i)
  change (siteAt i).offset + _ ≤ 180 at fit
  have bound : base.toNat + 180 ≤ 2^64 := h.valid
  have width : 0 < (siteAt i).encoding.width := by cases (siteAt i).encoding <;> simp [Encoding.width]
  have align := h.alignment
  rw [sitePC,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show (siteAt i).offset < 2^64 by omega),
    Nat.mod_eq_of_lt (show base.toNat + (siteAt i).offset < 2^64 by omega)]
  omega

end Discv5.OnMessagePacket.RISCV64
