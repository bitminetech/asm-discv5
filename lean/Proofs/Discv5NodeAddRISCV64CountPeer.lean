import Proofs.Discv5NodeAddRISCV64CheckRetirement
import Proofs.Discv5NodeAddRISCV64LinkedPeerFetch
import Proofs.Discv5NodeAddRISCV64PeerReplay
import Proofs.Discv5NodeAddRISCV64ObservedLoans
import Proofs.Discv5NodeCountRISCV64

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.LoadBE.RISCV64 (Site)
open Discv5.SetEndpoint.RISCV64 (ScalarRead ScalarWrite JumpAligned aligned_add decodeGPR_put_pc)


private theorem count_alignment {p : Placement} {s : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) :
    (childPC base .count).toNat % 4 = 0 := by
  have below := entry.codeBelow
  have align := entry.alignment
  change (base - 656#64).toNat % 4 = 0
  rw [BitVec.toNat_sub_of_le (show (656#64 : Address) ≤ base by change 656 ≤ base.toNat; omega)]
  change (base.toNat - 656) % 4 = 0
  omega

private theorem count_site_facts {site : Site} (member : site ∈ Discv5.Model.NodeCount.RISCV64.sites) :
    ScalarSupported site.scalar ∧
    (branchOffset site.scalar).toNat % 2 = 0 ∧ site.offset % 2 = 0 ∧
    ValidSite Discv5.Model.NodeCount.RISCV64.linkedBytes 88 site ∧
    Discv5.Model.NodeCount.RISCV64.executeLeaf site.instr = executeScalar site.scalar := by
  simp only [Discv5.Model.NodeCount.RISCV64.sites,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide,by decide,by decide,by (unfold ValidSite; dsimp only; decide +kernel),rfl⟩

private theorem count_scalar_read (s : Machine) (base next : Address) {site : Site}
    (member : site ∈ Discv5.Model.NodeCount.RISCV64.sites) :
    ScalarRead (put s .nextPC next) site.scalar = (Discv5.Model.NodeCount.RISCV64.observe base site s).data := by
  simp only [Discv5.Model.NodeCount.RISCV64.sites,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [ScalarRead,decodeGPR_put_pc,Discv5.Model.NodeCount.RISCV64.observe,
      Discv5.Model.NodeCount.RISCV64.observationAt] <;> rfl

private theorem count_scalar_write (s : Machine) {site : Site}
    (member : site ∈ Discv5.Model.NodeCount.RISCV64.sites) : ScalarWrite s site.scalar = none := by
  simp only [Discv5.Model.NodeCount.RISCV64.sites,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem count_inputs {p : Placement} {initial s : Machine} {base : Address}
    {site : Site} (member : site ∈ Discv5.Model.NodeCount.RISCV64.sites)
    (jump : JumpAligned (childPC base .count + BitVec.ofNat 64 site.offset) site.scalar)
    (grant : EventGranted p initial base
      (countAccess (Discv5.Model.NodeCount.RISCV64.observe (childPC base .count) site s)))
    (aligned : ∀ a, (Discv5.Model.NodeCount.RISCV64.observe (childPC base .count) site s).data =
      some (a,8) → a.toNat % 8 = 0) :
    ScalarLoans p initial (put s .nextPC
      (childPC base .count + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 site.encoding.width))
        (childPC base .count + BitVec.ofNat 64 site.offset) site.scalar := by
  refine ⟨?_,?_,?_,?_,jump⟩
  · intro a n seen i fit
    rw [count_scalar_read s (childPC base .count) _ member] at seen
    exact (grant.2.1 a n seen i fit).1
  · intro a n seen
    rw [count_scalar_write _ member] at seen
    contradiction
  · intro a seen
    rw [count_scalar_read s (childPC base .count) _ member] at seen
    exact aligned a seen
  · intro a seen
    rw [count_scalar_write _ member] at seen
    contradiction

theorem count_peer_retirement {p : Placement} {initial s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} {site : Site} (entry : Entry p initial base enr)
    (frame : Frame p initial s) (member : site ∈ Discv5.Model.NodeCount.RISCV64.sites)
    (pc : s.regs.get? .PC = some (childPC base .count + BitVec.ofNat 64 site.offset))
    (retired : (Discv5.Model.NodeCount.RISCV64.retireDecoded site.encoding.width site.instr).run s = .ok true t)
    (grant : EventGranted p initial base (countAccess
      (Discv5.Model.NodeCount.RISCV64.observe (childPC base .count) site s)))
    (readAligned : ∀ a, (Discv5.Model.NodeCount.RISCV64.observe (childPC base .count) site s).data =
      some (a,8) → a.toNat % 8 = 0) :
    Frame p initial t ∧ ∀ peer byte, PeerOutside p initial base peer →
      NativeStep base (patch s peer byte) (countAccess
        (Discv5.Model.NodeCount.RISCV64.observe (childPC base .count) site s)) (patch t peer byte) := by
  obtain ⟨supported,imm,even,geometry,scalar⟩ := count_site_facts member
  have aligned := count_alignment entry
  have pcEven : (childPC base .count + BitVec.ofNat 64 site.offset).toNat % 2 = 0 :=
    aligned_add (by decide) (by omega) (by
      rw [BitVec.toNat_ofNat,Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64)]
      exact even)
  have jump := jump_aligned _ _ pcEven imm
  have run := check_scalar_retirement entry frame pc supported (count_inputs member jump grant readAligned)
    (by simpa only [retireScalar,Discv5.Model.NodeCount.RISCV64.retireDecoded,scalar] using retired)
  refine ⟨run.1,?_⟩
  intro peer byte outside
  have fetched := linked_fetch_patch entry frame outside byte (childCode base .count)
    (by simp [codeRegions]) aligned (entry.childLoaded .count)
    (by unfold childCode; dsimp only; decide +kernel) geometry pc
  have profile := entry.platform.profile _ (patch_stable frame.1 outside.1 byte).1
  have decode := Discv5.Model.NodeCount.RISCV64.decoded_with_extensions (patch s peer byte) profile.1 profile.2 member
  have after : (Discv5.Model.NodeCount.RISCV64.retireDecoded site.encoding.width site.instr).run (patch s peer byte) =
      .ok true (patch t peer byte) := by
    simpa only [retireScalar,Discv5.Model.NodeCount.RISCV64.retireDecoded,scalar] using run.2.2 peer byte outside
  exact .count (.next site member pc fetched decode after (.done _))


theorem count_peer_replay {p : Placement} {initial s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p initial base enr) (frame : Frame p initial s)
    {trace : List Discv5.Model.NodeCount.RISCV64.Observation}
    (replay : Discv5.Model.NodeCount.RISCV64.Replay (childPC base .count) s trace t)
    (grants : ∀ e ∈ trace, EventGranted p initial base (countAccess e))
    (aligned : ∀ e ∈ trace, ∀ a, e.data = some (a,8) → a.toNat % 8 = 0) :
    PeerReplay p initial base s (trace.map countAccess) t := by
  induction replay with
  | done => exact .done _
  | next site member pc fetched decoded retired rest ih =>
    obtain ⟨post,commute⟩ := count_peer_retirement entry frame member pc retired
      (grants _ List.mem_cons_self) (aligned _ List.mem_cons_self)
    exact .next (.count (.next site member pc fetched decoded retired (.done _))) commute
      (ih post (fun e seen => grants e (List.mem_cons_of_mem _ seen))
        (fun e seen => aligned e (List.mem_cons_of_mem _ seen)))

end Discv5.NodeAdd.RISCV64
