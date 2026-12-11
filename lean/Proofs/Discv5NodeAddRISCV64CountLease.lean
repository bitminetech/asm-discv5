import Proofs.Discv5NodeAddRISCV64Count

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.RISCV64.LinkedFetch (offset_in_region)
open Discv5.SetEndpoint.RISCV64 (aligned_add)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

private theorem count_code {base a : Address}
    (within : (childCode base .count).Contains a) : Text base a :=
  ⟨childCode base .count, by simp [codeRegions], within⟩

theorem count_data_in {p : Placement} {s t : Machine} {a : Address}
    (ctx : Discv5.Requirements.NodeCount.RISCV64.scratchExtent t = ⟨scratchBase s,16⟩)
    (tbl : Discv5.Requirements.NodeCount.RISCV64.tableExtent (view p t) t = tableLoan p s)
    (access : (Discv5.Requirements.NodeCount.RISCV64.scratchExtent t).Contains a ∨
      (Discv5.Requirements.NodeCount.RISCV64.tableExtent (view p t) t).Contains a) :
    Readable p s a := by
  rcases access with scratch | table
  · rw [ctx] at scratch
    have lo := scratch.1
    have hi := scratch.2
    change (scratchBase s).toNat ≤ a.toNat at lo
    change a.toNat < (scratchBase s).toNat + 16 at hi
    refine ⟨RISCV64.scratch s,by simp [readRegions],lo,?_⟩
    change a.toNat < (scratchBase s).toNat + 32
    omega
  · exact ⟨tableLoan p s,by simp [readRegions],tbl ▸ table⟩

theorem count_input_aligned {p : Placement} {s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t)
    (ctx : Discv5.Requirements.NodeCount.RISCV64.scratchExtent t = ⟨scratchBase s,16⟩)
    (tbl : Discv5.Requirements.NodeCount.RISCV64.tableExtent (view p t) t = tableLoan p s)
    (u : Machine) (preserves : Discv5.Model.NodeCount.RISCV64.Preserves t u)
    (address : Address) (width : Nat) (accepted : width = 1 ∨ width = 8)
    (allowed : Discv5.Model.NodeCount.RISCV64.authorizes
      (Discv5.Requirements.NodeCount.RISCV64.scratchExtent t)
      (Discv5.Requirements.NodeCount.RISCV64.tableExtent (view p t) t) address width)
    (aligned : address.toNat % width = 0) : OrdinaryRead (view p t) u address width (.Load .Data) := by
  have same : view p u = view p t := by unfold view; rw [preserves.memory]
  rw [← same]
  exact (entry.platform.readRAM u (count_frame frame preserves).1 address width
    (accepted.elim .inl (fun h => .inr (.inr h)))
    (fun i fit => count_data_in ctx tbl (allowed.elim (fun first => .inl (first i fit)) (fun second => .inr (second i fit))))
    aligned).ordinary

theorem count_environment {p : Placement} {s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t)
    (ctx : Discv5.Requirements.NodeCount.RISCV64.scratchExtent t = ⟨scratchBase s,16⟩)
    (tbl : Discv5.Requirements.NodeCount.RISCV64.tableExtent (view p t) t = tableLoan p s) :
    Discv5.Model.NodeCount.RISCV64.ReplayEnvironment (view p t) t (childPC base .count)
      (Discv5.Requirements.NodeCount.RISCV64.scratchExtent t)
      (Discv5.Requirements.NodeCount.RISCV64.tableExtent (view p t) t) := by
  have codeValid := entry.textValid (childCode base .count) (by simp [codeRegions])
  have low := entry.codeBelow
  have alignment := entry.alignment
  have codeNat : (childPC base .count).toNat = base.toNat - 656 :=
    BitVec.toNat_sub_of_le (show 656 ≤ base.toNat by omega)
  refine ⟨?_,?_,codeValid,by rw [codeNat]; omega⟩
  · refine {
      user := (frame.1.1.registers .cur_privilege rfl).trans entry.platform.user
      profile := fun u proof => entry.platform.profile u (count_frame frame proof).1.1
      fetchRAM := ?_
      dataRAM := fun u proof addr w width aligned allowed =>
        count_input_aligned entry frame ctx tbl u proof addr w width allowed aligned
      addressUnmasked := ?_
      status := ?_
      translation := ?_
      executeGrant := fun a within => (entry.platform.execGrant a (count_code within)).1
      readGrant := fun a within => (entry.platform.readGrant a (count_data_in ctx tbl within)).1
    }
    · intro u proof addr w width granule
      have grant := entry.platform.fetchRAM u (count_frame frame proof).1 addr w width
        (fun j fit => count_code (granule j fit))
      have mapping : view p u = view p t := by unfold view; rw [proof.memory]
      rw [mapping] at grant
      exact grant.ordinary
    · intro u proof addr w width has
      have positive : 0 < w := by rcases width with rfl | rfl <;> decide
      have within : (Discv5.Requirements.NodeCount.RISCV64.scratchExtent t).Contains (addr + BitVec.ofNat 64 0) ∨
          (Discv5.Requirements.NodeCount.RISCV64.tableExtent (view p t) t).Contains (addr + BitVec.ofNat 64 0) :=
        has.elim (fun first => .inl (first 0 positive)) (fun second => .inr (second 0 positive))
      have access := count_data_in ctx tbl within
      exact entry.platform.addressUnmasked u (count_frame frame proof).1 addr
        (by simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] using access)
    · obtain ⟨status,_,inReg,noMPRV,_⟩ := entry.platform.dataProfile t frame.1
      exact ⟨status,inReg,noMPRV⟩
    · intro u proof
      obtain ⟨_,mode,_,_,translate⟩ := entry.platform.dataProfile u (count_frame frame proof).1
      exact ⟨mode,translate⟩
  · intro i hi
    have extent : Discv5.Model.NodeCount.RISCV64.linkedBytes.length ≤ Discv5.Model.NodeCount.RISCV64.executableExtent :=
      by decide +kernel
    have text := count_code (offset_in_region codeValid (show i < Discv5.Model.NodeCount.RISCV64.executableExtent by omega))
    exact (code_unchanged entry frame text).trans (entry.childLoaded .count i hi)

end Discv5.NodeAdd.RISCV64
