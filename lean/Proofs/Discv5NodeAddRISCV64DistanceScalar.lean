import Proofs.Discv5NodeAddRISCV64BucketScalar
import Proofs.Discv5LogDistanceRISCV64Fetch

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Placement Access observe)
open Discv5.SetEndpoint.RISCV64 (JumpAligned aligned_add decodeGPR decodeGPR_put_pc regNumber)

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private theorem distance_site_scalar {site : Site} (member : site ∈ Discv5.LogDistance.RISCV64.sites) :
    Discv5.LogDistance.RISCV64.executeLeaf site.instr = executeScalar site.scalar := by
  simp only [Discv5.LogDistance.RISCV64.sites,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem distance_shape {site : Site} (member : site ∈ Discv5.LogDistance.RISCV64.sites) :
    ScalarSupported site.scalar ∧ (branchOffset site.scalar).toNat % 2 = 0 ∧ site.offset % 2 = 0 ∧
    (∀ dst, scalarDestination site.scalar = some dst → regNumber dst ≠ 2) ∧ stackMotion site.scalar = none := by
  simp only [Discv5.LogDistance.RISCV64.sites,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide,by decide,by decide,by decide +kernel,rfl⟩

private theorem distance_read (s : Machine) (next pc : Address) {site : Site}
    (member : site ∈ Discv5.LogDistance.RISCV64.sites) :
    Discv5.SetEndpoint.RISCV64.ScalarRead (put s .nextPC next) site.scalar =
      (distanceAccess (Discv5.LogDistance.RISCV64.observe pc site
        (Discv5.LogDistance.RISCV64.loadAddress site s))).read ∨
    Discv5.SetEndpoint.RISCV64.ScalarRead (put s .nextPC next) site.scalar = none := by
  simp only [Discv5.LogDistance.RISCV64.sites,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try exact .inr rfl
  all_goals simp only [Discv5.SetEndpoint.RISCV64.ScalarRead,decodeGPR_put_pc]
  · change ((s.regs.get? .x6).map (fun v => (v+0#64,1))) = _ ∨ _ = none
    cases h : s.regs.get? .x6 with
    | none =>
      refine .inr ?_
      change Option.map (fun (v : Address) => (v + 0#64,1)) (s.regs.get? .x6) = none
      rw [h]; rfl
    | some a => exact .inl (by simp [distanceAccess,Discv5.LogDistance.RISCV64.observe,
        Discv5.LogDistance.RISCV64.loadAddress,h])
  · change ((s.regs.get? .x7).map (fun v => (v+0#64,1))) = _ ∨ _ = none
    cases h : s.regs.get? .x7 with
    | none =>
      refine .inr ?_
      change Option.map (fun (v : Address) => (v + 0#64,1)) (s.regs.get? .x7) = none
      rw [h]; rfl
    | some a => exact .inl (by simp [distanceAccess,Discv5.LogDistance.RISCV64.observe,
        Discv5.LogDistance.RISCV64.loadAddress,h])

private theorem distance_no_write (s : Machine) {site : Site}
    (member : site ∈ Discv5.LogDistance.RISCV64.sites) :
    Discv5.SetEndpoint.RISCV64.ScalarWrite s site.scalar = none := by
  simp only [Discv5.LogDistance.RISCV64.sites,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private def distanceFetchSite (site : Site) : Discv5.LoadBE.RISCV64.Site :=
  ⟨site.offset,(match site.encoding with | .compressed h => .compressed h | .base w => .base w),site.instr,site.scalar⟩

private theorem distance_fetch_geometry {site : Site} (member : site ∈ Discv5.LogDistance.RISCV64.sites) :
    ValidSite (Discv5.LogDistance.Image.riscv64Bytes) 64 (distanceFetchSite site) := by
  simp only [Discv5.LogDistance.RISCV64.sites,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (unfold ValidSite distanceFetchSite; dsimp only; decide +kernel)

private theorem distance_alignment {p : Placement} {s : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) :
    (logCode base).base.toNat % 4 = 0 := by
  have below := entry.codeBelow
  have align := entry.alignment
  change (base - 880#64 - 6688#64).toNat % 4 = 0
  rw [BitVec.sub_sub]
  change (base - 7568#64).toNat % 4 = 0
  rw [BitVec.toNat_sub_of_le (show (7568#64 : Address) ≤ base by change 7568 ≤ base.toNat; omega)]
  change (base.toNat - 7568) % 4 = 0
  omega

theorem distance_scalar_step {p : Placement} {initial s t : Machine} {base sp : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p initial base enr)
    (frame : Frame p initial s) {site : Site} (member : site ∈ Discv5.LogDistance.RISCV64.sites)
    (pc : s.regs.get? .PC = some ((logCode base).base + BitVec.ofNat 64 site.offset))
    (retired : (Discv5.LogDistance.RISCV64.retireDecoded site.encoding.width site.instr).run s = .ok true t)
    (kept : Discv5.LogDistance.RISCV64.EnvironmentSame s t)
    (atSP : s.regs.get? .x2 = some sp)
    (grant : EventGranted p initial base (distanceAccess (Discv5.LogDistance.RISCV64.observe
      ((logCode base).base + BitVec.ofNat 64 site.offset) site (Discv5.LogDistance.RISCV64.loadAddress site s)))) :
    let e := distanceAccess (Discv5.LogDistance.RISCV64.observe
      ((logCode base).base + BitVec.ofNat 64 site.offset) site (Discv5.LogDistance.RISCV64.loadAddress site s))
    Frame p initial t ∧ t.regs.get? .x2 = some sp ∧
      (∀ peer byte, PeerOutside p initial base peer →
        NativeStep base (patch s peer byte) e (patch t peer byte)) := by
  let addr := (logCode base).base + BitVec.ofNat 64 site.offset
  let e := distanceAccess (Discv5.LogDistance.RISCV64.observe addr site (Discv5.LogDistance.RISCV64.loadAddress site s))
  change Frame p initial t ∧ t.regs.get? .x2 = some sp ∧ _
  obtain ⟨supported,imm,even,fixed,unchanged⟩ := distance_shape member
  have aligned := distance_alignment entry
  have pcEven : addr.toNat % 2 = 0 := aligned_add (by decide) (by omega) (by
    rw [BitVec.toNat_ofNat,Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64)]
    exact even)
  have jump := jump_aligned addr _ pcEven imm
  let next := addr + BitVec.ofNat 64 site.encoding.width
  have loans : ScalarLoans p initial (put s .nextPC next) addr site.scalar := by
    have read := distance_read s next addr member
    have write := distance_no_write (put s .nextPC next) member
    refine ⟨?_,?_,?_,?_,jump⟩
    · intro a w seen i fit
      rw [seen] at read
      rcases read with known | bad
      · exact (grant.2.1 a w known.symm i fit).1
      · contradiction
    · intro a w seen
      rw [write] at seen; contradiction
    · intro a seen
      rw [seen] at read
      rcases read with known | bad
      · cases data : (Discv5.LogDistance.RISCV64.observe addr site (Discv5.LogDistance.RISCV64.loadAddress site s)).data <;>
          simp [distanceAccess,data] at known
      · contradiction
    · intro a seen
      rw [write] at seen; contradiction
  have run := check_scalar_retirement entry frame pc supported loans
    (by simpa only [retireScalar,Discv5.LogDistance.RISCV64.retireDecoded,distance_site_scalar member] using retired)
  refine ⟨run.1,?_,?_⟩
  · simpa [stackValue,unchanged] using run.2.1 (.inr fixed) sp atSP
  · intro peer byte outside
    have fetched := linked_fetch_patch entry frame outside byte (logCode base)
      (by simp [codeRegions]) aligned entry.logLoaded
      (by unfold logCode Discv5.Bucket.RISCV64.calleeCode Discv5.LogDistance.RISCV64.textRegion
          dsimp only
          decide +kernel) (distance_fetch_geometry member) pc
    have sameFetch : (distanceFetchSite site).encoding.fetchResult = site.encoding.fetchResult := by
      cases h : site.encoding <;> simp [distanceFetchSite,h] <;> rfl
    rw [sameFetch] at fetched
    have profile := entry.platform.profile _ (patch_stable frame.1 outside.1 byte).1
    have decode := Discv5.LogDistance.RISCV64.decoded_with_extensions (patch s peer byte) profile.1 profile.2 member
    have after : (Discv5.LogDistance.RISCV64.retireDecoded site.encoding.width site.instr).run (patch s peer byte) =
        .ok true (patch t peer byte) := by
      simpa only [retireScalar,Discv5.LogDistance.RISCV64.retireDecoded,distance_site_scalar member] using run.2.2 peer byte outside
    have pcPatch : (patch s peer byte).regs.get? .PC = some addr := pc
    have keptPatch : Discv5.LogDistance.RISCV64.EnvironmentSame (patch s peer byte) (patch t peer byte) :=
      ⟨kept.protectedRegisters,congrArg (fun memory => memory.insert peer.toNat byte) kept.memory,
        kept.tags,kept.effects,kept.counter,kept.choice⟩
    exact .distance (.next site member pcPatch fetched decode after keptPatch (.done _))

end Discv5.NodeAdd.RISCV64
