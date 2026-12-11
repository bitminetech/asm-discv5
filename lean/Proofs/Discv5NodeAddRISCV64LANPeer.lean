import Proofs.Discv5NodeAddRISCV64CheckRetirement
import Proofs.Discv5NodeAddRISCV64LinkedPeerFetch
import Proofs.Discv5NodeAddRISCV64PeerReplay
import Proofs.Discv5NodeAddRISCV64ObservedLoans
import Proofs.Discv5IPLANRISCV64Flow
import Proofs.Discv5IPLANRISCV64

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.LoadBE.RISCV64 (Site)
open Discv5.SetEndpoint.RISCV64 (ScalarRead ScalarWrite JumpAligned aligned_add decodeGPR_put_pc)


theorem lan_alignment {p : Placement} {s : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) :
    (lanCode base).base.toNat % 4 = 0 := by
  have below := entry.codeBelow
  have align := entry.alignment
  change (base - 320#64 - 240#64).toNat % 4 = 0
  rw [BitVec.sub_sub]
  change (base - 560#64).toNat % 4 = 0
  rw [BitVec.toNat_sub_of_le (show (560#64 : Address) ≤ base by change 560 ≤ base.toNat; omega)]
  change (base.toNat - 560) % 4 = 0
  omega

theorem lan_site_facts {site : Site} (member : site ∈ Discv5.IPLAN.RISCV64.sites) :
    ScalarSupported site.scalar ∧
    (branchOffset site.scalar).toNat % 2 = 0 ∧ site.offset % 2 = 0 ∧
    (∀ dst, scalarDestination site.scalar = some dst → Discv5.SetEndpoint.RISCV64.regNumber dst ≠ 2) ∧
    stackMotion site.scalar = none ∧
    ValidSite Discv5.IPLAN.RISCV64.imageBytes 172 site ∧
    Discv5.IPLAN.RISCV64.executeLeaf site.instr = executeScalar site.scalar := by
  simp only [Discv5.IPLAN.RISCV64.sites,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide,by decide,by decide,by decide +kernel,rfl,by (unfold ValidSite; dsimp only; decide +kernel),rfl⟩

private theorem lan_observed_read {site : Site} (member : site ∈ Discv5.IPLAN.RISCV64.sites)
    (s : Machine) (base next : Address) :
    ScalarRead (put s .nextPC next) site.scalar = (Discv5.IPLAN.RISCV64.observe base site s).read := by
  simp only [Discv5.IPLAN.RISCV64.sites,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try rfl
  all_goals
    change Option.map _ (Discv5.SetEndpoint.RISCV64.decodeGPR (put s .nextPC next) _) = _
    rw [decodeGPR_put_pc]
    rfl

theorem lan_inputs {p : Placement} {initial s : Machine} {base : Address}
    {site : Site} (member : site ∈ Discv5.IPLAN.RISCV64.sites)
    (jump : JumpAligned ((lanCode base).base + BitVec.ofNat 64 site.offset) site.scalar)
    (grant : EventGranted p initial base (lanAccess (Discv5.IPLAN.RISCV64.observe (lanCode base).base site s)))
    (aligned : WordEventAligned (lanAccess (Discv5.IPLAN.RISCV64.observe (lanCode base).base site s))) :
    ScalarLoans p initial (put s .nextPC
      ((lanCode base).base + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 site.encoding.width))
        ((lanCode base).base + BitVec.ofNat 64 site.offset) site.scalar := by
  refine ⟨?_,?_,?_,?_,jump⟩
  · intro a n seen i fit
    rw [lan_observed_read member s (lanCode base).base] at seen
    exact (grant.2.1 a n seen i fit).1
  · intro a n seen
    simp only [Discv5.IPLAN.RISCV64.sites,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> contradiction
  · intro a seen
    rw [lan_observed_read member s (lanCode base).base] at seen
    exact aligned.1 a seen
  · intro a seen
    simp only [Discv5.IPLAN.RISCV64.sites,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> contradiction

theorem lan_peer_retirement {p : Placement} {initial s t : Machine} {base stop : Address}
    {enr : EthLib.Networking.Enr.Enr} {site : Site} (entry : Entry p initial base enr)
    (frame : Frame p initial s) (member : site ∈ Discv5.IPLAN.RISCV64.sites)
    (pc : s.regs.get? .PC = some ((lanCode base).base + BitVec.ofNat 64 site.offset))
    (retired : (Discv5.IPLAN.RISCV64.retireDecoded site.encoding.width site.instr).run s = .ok true t)
    (grant : EventGranted p initial base (lanAccess (Discv5.IPLAN.RISCV64.observe (lanCode base).base site s)))
    (alignedEvent : WordEventAligned (lanAccess (Discv5.IPLAN.RISCV64.observe (lanCode base).base site s)))
    (inside : Discv5.IPLAN.RISCV64.pc s ≠ stop) :
    Frame p initial t ∧ (∀ sp, s.regs.get? .x2 = some sp → t.regs.get? .x2 = some sp) ∧ ∀ peer byte, PeerOutside p initial base peer →
      NativeStep base (patch s peer byte) (lanAccess (Discv5.IPLAN.RISCV64.observe (lanCode base).base site s)) (patch t peer byte) := by
  obtain ⟨supported,imm,even,stackFixed,unchanged,geometry,scalar⟩ := lan_site_facts member
  have aligned := lan_alignment entry
  have pcEven : ((lanCode base).base + BitVec.ofNat 64 site.offset).toNat % 2 = 0 :=
    aligned_add (by decide) (by omega) (by
      rw [BitVec.toNat_ofNat,Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64)]
      exact even)
  have jump := jump_aligned _ _ pcEven imm
  have run := check_scalar_retirement entry frame pc supported (lan_inputs member jump grant alignedEvent)
    (by simpa only [retireScalar,Discv5.IPLAN.RISCV64.retireDecoded,scalar] using retired)
  refine ⟨run.1,?_,?_⟩
  · intro addr sp
    simpa [stackValue,unchanged] using run.2.1 (.inr stackFixed) addr sp
  intro peer byte outside
  have fetched := linked_fetch_patch entry frame outside byte (lanCode base)
    (by simp [codeRegions]) aligned entry.lanLoaded
    (by unfold lanCode Discv5.IPFits.RISCV64.lanCode; dsimp only; decide +kernel) geometry pc
  have profile := entry.platform.profile _ (patch_stable frame.1 outside.1 byte).1
  have decode := Discv5.IPLAN.RISCV64.decoded_with_extensions (patch s peer byte) profile.1 profile.2 member
  have after : (Discv5.IPLAN.RISCV64.retireDecoded site.encoding.width site.instr).run (patch s peer byte) =
      .ok true (patch t peer byte) := by
    simpa only [retireScalar,Discv5.IPLAN.RISCV64.retireDecoded,scalar] using run.2.2 peer byte outside
  exact .lan (.next site member pc inside fetched decode after (.done _))

end Discv5.NodeAdd.RISCV64
