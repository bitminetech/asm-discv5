import Proofs.Discv5NodeAddRISCV64CheckRetirement
import Proofs.Discv5NodeAddRISCV64LinkedPeerFetch
import Proofs.Discv5NodeAddRISCV64PeerReplay
import Proofs.Discv5NodeAddRISCV64ObservedLoans
import Proofs.Discv5PrefixEqualRISCV64

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.LoadBE.RISCV64 (Site)
open Discv5.SetEndpoint.RISCV64 (ScalarRead ScalarWrite JumpAligned aligned_add decodeGPR_put_pc)


theorem prefix_alignment {p : Placement} {s : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) :
    (prefixCode base).base.toNat % 4 = 0 := by
  have below := entry.codeBelow
  have align := entry.alignment
  change (base - 320#64 - 64#64).toNat % 4 = 0
  rw [BitVec.sub_sub]
  change (base - 384#64).toNat % 4 = 0
  rw [BitVec.toNat_sub_of_le (show (384#64 : Address) ≤ base by change 384 ≤ base.toNat; omega)]
  change (base.toNat - 384) % 4 = 0
  omega

theorem prefix_site_facts {site : Site} (member : site ∈ Discv5.Model.PrefixEqual.RISCV64.sites) :
    ScalarSupported site.scalar ∧
    (branchOffset site.scalar).toNat % 2 = 0 ∧ site.offset % 2 = 0 ∧
    (∀ dst, scalarDestination site.scalar = some dst → Discv5.SetEndpoint.RISCV64.regNumber dst ≠ 2) ∧
    stackMotion site.scalar = none ∧
    ValidSite Discv5.Model.PrefixEqual.RISCV64.linkedBytes 60 site ∧
    Discv5.Model.PrefixEqual.RISCV64.executeLeaf site.instr = executeScalar site.scalar := by
  simp only [Discv5.Model.PrefixEqual.RISCV64.sites,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide,by decide,by decide,by decide +kernel,rfl,by (unfold ValidSite; dsimp only; decide +kernel),rfl⟩

theorem prefix_inputs {p : Placement} {initial s : Machine} {base : Address}
    {site : Site} (member : site ∈ Discv5.Model.PrefixEqual.RISCV64.sites)
    (jump : JumpAligned ((prefixCode base).base + BitVec.ofNat 64 site.offset) site.scalar)
    (grant : EventGranted p initial base (prefixAccess (Discv5.Model.PrefixEqual.RISCV64.observe (prefixCode base).base site s))) :
    ScalarLoans p initial (put s .nextPC
      ((prefixCode base).base + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 site.encoding.width))
        ((prefixCode base).base + BitVec.ofNat 64 site.offset) site.scalar := by
  simp only [Discv5.Model.PrefixEqual.RISCV64.sites,List.mem_cons,List.not_mem_nil,or_false] at member
  refine ⟨?_,?_,?_,?_,jump⟩
  · intro a n seen i fit
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try contradiction
    all_goals simp only [ScalarRead,decodeGPR_put_pc] at seen
    · change ((s.regs.get? .x10).map (fun v => (v + 0#64,1))) = _ at seen
      cases known : s.regs.get? .x10 with
      | none => simp [known] at seen
      | some v =>
        simp [known] at seen
        obtain ⟨rfl,rfl⟩ := seen
        exact (grant.2.1 v 1 (by simp [prefixAccess,
          Discv5.Model.PrefixEqual.RISCV64.observe,Discv5.Model.PrefixEqual.RISCV64.observationAt,
          Discv5.Model.PrefixEqual.RISCV64.left,known]) i fit).1
    · change ((s.regs.get? .x11).map (fun v => (v + 0#64,1))) = _ at seen
      cases known : s.regs.get? .x11 with
      | none => simp [known] at seen
      | some v =>
        simp [known] at seen
        obtain ⟨rfl,rfl⟩ := seen
        exact (grant.2.1 v 1 (by simp [prefixAccess,
          Discv5.Model.PrefixEqual.RISCV64.observe,Discv5.Model.PrefixEqual.RISCV64.observationAt,
          Discv5.Model.PrefixEqual.RISCV64.right,known]) i fit).1
    · change ((s.regs.get? .x10).map (fun v => (v + 0#64,1))) = _ at seen
      cases known : s.regs.get? .x10 with
      | none => simp [known] at seen
      | some v =>
        simp [known] at seen
        obtain ⟨rfl,rfl⟩ := seen
        exact (grant.2.1 v 1 (by simp [prefixAccess,
          Discv5.Model.PrefixEqual.RISCV64.observe,Discv5.Model.PrefixEqual.RISCV64.observationAt,
          Discv5.Model.PrefixEqual.RISCV64.left,known]) i fit).1
    · change ((s.regs.get? .x11).map (fun v => (v + 0#64,1))) = _ at seen
      cases known : s.regs.get? .x11 with
      | none => simp [known] at seen
      | some v =>
        simp [known] at seen
        obtain ⟨rfl,rfl⟩ := seen
        exact (grant.2.1 v 1 (by simp [prefixAccess,
          Discv5.Model.PrefixEqual.RISCV64.observe,Discv5.Model.PrefixEqual.RISCV64.observationAt,
          Discv5.Model.PrefixEqual.RISCV64.right,known]) i fit).1
  · intro a n seen
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> contradiction
  · intro a seen
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try contradiction
    all_goals simp only [ScalarRead,decodeGPR_put_pc] at seen
    · change ((s.regs.get? .x10).map (fun v => (v + 0#64,1))) = _ at seen
      cases s.regs.get? .x10 <;> simp at seen
    · change ((s.regs.get? .x11).map (fun v => (v + 0#64,1))) = _ at seen
      cases s.regs.get? .x11 <;> simp at seen
    · change ((s.regs.get? .x10).map (fun v => (v + 0#64,1))) = _ at seen
      cases s.regs.get? .x10 <;> simp at seen
    · change ((s.regs.get? .x11).map (fun v => (v + 0#64,1))) = _ at seen
      cases s.regs.get? .x11 <;> simp at seen
  · intro a seen
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> contradiction

theorem prefix_peer_retirement {p : Placement} {initial s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} {site : Site} (entry : Entry p initial base enr)
    (frame : Frame p initial s) (member : site ∈ Discv5.Model.PrefixEqual.RISCV64.sites)
    (pc : s.regs.get? .PC = some ((prefixCode base).base + BitVec.ofNat 64 site.offset))
    (retired : (Discv5.Model.PrefixEqual.RISCV64.retireDecoded site.encoding.width site.instr).run s = .ok true t)
    (grant : EventGranted p initial base (prefixAccess (Discv5.Model.PrefixEqual.RISCV64.observe (prefixCode base).base site s))) :
    Frame p initial t ∧ (∀ sp, s.regs.get? .x2 = some sp → t.regs.get? .x2 = some sp) ∧ ∀ peer byte, PeerOutside p initial base peer →
      NativeStep base (patch s peer byte) (prefixAccess (Discv5.Model.PrefixEqual.RISCV64.observe (prefixCode base).base site s)) (patch t peer byte) := by
  obtain ⟨supported,imm,even,stackFixed,unchanged,geometry,scalar⟩ := prefix_site_facts member
  have aligned := prefix_alignment entry
  have pcEven : ((prefixCode base).base + BitVec.ofNat 64 site.offset).toNat % 2 = 0 :=
    aligned_add (by decide) (by omega) (by
      rw [BitVec.toNat_ofNat,Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64)]
      exact even)
  have jump := jump_aligned _ _ pcEven imm
  have run := check_scalar_retirement entry frame pc supported (prefix_inputs member jump grant)
    (by simpa only [retireScalar,Discv5.Model.PrefixEqual.RISCV64.retireDecoded,scalar] using retired)
  refine ⟨run.1,?_,?_⟩
  · intro addr sp
    simpa [stackValue,unchanged] using run.2.1 (.inr stackFixed) addr sp
  intro peer byte outside
  have fetched := linked_fetch_patch entry frame outside byte (prefixCode base)
    (by simp [codeRegions]) aligned entry.prefixLoaded
    (by unfold prefixCode Discv5.IPFits.RISCV64.prefixCode; dsimp only; decide +kernel) geometry pc
  have profile := entry.platform.profile _ (patch_stable frame.1 outside.1 byte).1
  have decode := Discv5.Model.PrefixEqual.RISCV64.decoded_with_extensions (patch s peer byte) profile.1 profile.2 member
  have after : (Discv5.Model.PrefixEqual.RISCV64.retireDecoded site.encoding.width site.instr).run (patch s peer byte) =
      .ok true (patch t peer byte) := by
    simpa only [retireScalar,Discv5.Model.PrefixEqual.RISCV64.retireDecoded,scalar] using run.2.2 peer byte outside
  exact .prefix (.next site member pc fetched decode after (.done _))

end Discv5.NodeAdd.RISCV64
