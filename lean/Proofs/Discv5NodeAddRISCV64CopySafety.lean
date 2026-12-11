import Proofs.Discv5NodeAddRISCV64CopyBoundary
import Proofs.Discv5NodeAddRISCV64CheckRetirement
import Proofs.Discv5NodeAddRISCV64LinkedPeerFetch
import Proofs.Discv5NodeAddRISCV64PeerReplay
import Proofs.Discv5NodeAddRISCV64ObservedLoans

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LoadBE.RISCV64 (Site)
open Discv5.SetEndpoint.RISCV64 (ScalarRead ScalarWrite JumpAligned aligned_add decodeGPR_put_pc regNumber)

set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

private theorem copy_alignment {p : Placement} {s : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) : (childPC base .copy).toNat % 4 = 0 := by
  have below := entry.codeBelow
  have align := entry.alignment
  change (base - 7664#64).toNat % 4 = 0
  rw [BitVec.toNat_sub_of_le (show (7664#64 : Address) ≤ base from below)]
  change (base.toNat - 7664) % 4 = 0
  omega

private theorem copy_site_facts {site : Site} (member : site ∈ Discv5.Copy.RISCV64.sites) :
    ScalarSupported site.scalar ∧
    (branchOffset site.scalar).toNat % 2 = 0 ∧ site.offset % 2 = 0 ∧
    ValidSite Discv5.Copy.RISCV64.imageBytes 20 site ∧
    Discv5.Copy.RISCV64.executeLeaf site.instr = executeScalar site.scalar := by
  simp only [Discv5.Copy.RISCV64.sites,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide,by decide,by decide,by (unfold ValidSite; dsimp only; decide +kernel),rfl⟩

private theorem copy_scalar_loans {p : Placement} {initial s : Machine} {base : Address}
    {site : Site} (member : site ∈ Discv5.Copy.RISCV64.sites)
    (jump : JumpAligned (childPC base .copy + BitVec.ofNat 64 site.offset) site.scalar)
    (grant : EventGranted p initial base (copyAccess (Discv5.Copy.RISCV64.observe
      (childPC base .copy + BitVec.ofNat 64 site.offset) site
      (Discv5.Copy.RISCV64.pointer s) (Discv5.Copy.RISCV64.sourcePointer s)))) :
    ScalarLoans p initial (put s .nextPC
      (childPC base .copy + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 site.encoding.width))
        (childPC base .copy + BitVec.ofNat 64 site.offset) site.scalar := by
  refine ⟨?_,?_,?_,?_,jump⟩
  · intro a n seen i fit
    simp only [Discv5.Copy.RISCV64.sites,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try contradiction
    simp only [ScalarRead, decodeGPR_put_pc] at seen
    change ((s.regs.get? .x11).map (fun v => (v + 0#64,1))) = _ at seen
    cases known : s.regs.get? .x11 with
    | none => simp [known] at seen
    | some v =>
      simp [known] at seen
      obtain ⟨rfl,rfl⟩ := seen
      exact (grant.2.1 v 1 (by simp [copyAccess,Discv5.Copy.RISCV64.observe,
        Discv5.Copy.RISCV64.sourcePointer,known]) i fit).1
  · intro a n seen i fit
    simp only [Discv5.Copy.RISCV64.sites,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try contradiction
    simp only [ScalarWrite, decodeGPR_put_pc] at seen
    change ((s.regs.get? .x10).map (fun v => (v + 0#64,1))) = _ at seen
    cases known : s.regs.get? .x10 with
    | none => simp [known] at seen
    | some v =>
      simp [known] at seen
      obtain ⟨rfl,rfl⟩ := seen
      exact (grant.2.2 v 1 (by simp [copyAccess,Discv5.Copy.RISCV64.observe,
        Discv5.Copy.RISCV64.pointer,known]) i fit).1
  · intro _ seen
    simp only [Discv5.Copy.RISCV64.sites,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try contradiction
    simp only [ScalarRead, decodeGPR_put_pc] at seen
    change ((s.regs.get? .x11).map (fun v => (v + 0#64,1))) = _ at seen
    cases s.regs.get? .x11 <;> simp at seen
  · intro _ seen
    simp only [Discv5.Copy.RISCV64.sites,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try contradiction
    simp only [ScalarWrite, decodeGPR_put_pc] at seen
    change ((s.regs.get? .x10).map (fun v => (v + 0#64,1))) = _ at seen
    cases s.regs.get? .x10 <;> simp at seen

private theorem copy_retirement {p : Placement} {initial s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} {site : Site} (entry : Entry p initial base enr)
    (frame : Frame p initial s) (member : site ∈ Discv5.Copy.RISCV64.sites)
    (pc : s.regs.get? .PC = some (childPC base .copy + BitVec.ofNat 64 site.offset))
    (retired : (Discv5.Copy.RISCV64.retireDecoded site.encoding.width site.instr).run s = .ok true t)
    (kept : Discv5.Copy.RISCV64.Kept s t)
    (grant : EventGranted p initial base (copyAccess (Discv5.Copy.RISCV64.observe
      (childPC base .copy + BitVec.ofNat 64 site.offset) site
      (Discv5.Copy.RISCV64.pointer s) (Discv5.Copy.RISCV64.sourcePointer s)))) :
    Frame p initial t ∧ ∀ peer byte, PeerOutside p initial base peer →
      NativeStep base (patch s peer byte) (copyAccess (Discv5.Copy.RISCV64.observe
        (childPC base .copy + BitVec.ofNat 64 site.offset) site
        (Discv5.Copy.RISCV64.pointer s) (Discv5.Copy.RISCV64.sourcePointer s))) (patch t peer byte) := by
  obtain ⟨supported,imm,even,geometry,scalar⟩ := copy_site_facts member
  have aligned := copy_alignment entry
  have pcEven : (childPC base .copy + BitVec.ofNat 64 site.offset).toNat % 2 = 0 :=
    aligned_add (by decide) (by omega) (by
      rw [BitVec.toNat_ofNat,Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64)]
      exact even)
  have jump := jump_aligned _ _ pcEven imm
  have run := check_scalar_retirement entry frame pc supported (copy_scalar_loans member jump grant)
    (by simpa only [retireScalar,Discv5.Copy.RISCV64.retireDecoded,scalar] using retired)
  refine ⟨run.1,?_⟩
  intro peer byte outside
  have fetched := linked_fetch_patch entry frame outside byte (childCode base .copy)
    (by simp [codeRegions]) aligned (entry.childLoaded .copy) (by unfold childCode Discv5.Copy.RISCV64.codeRegion; dsimp only; decide +kernel) geometry pc
  have profile := entry.platform.profile _ (patch_stable frame.1 outside.1 byte).1
  have decode := Discv5.Copy.RISCV64.decoded_with_extensions (patch s peer byte) profile.1 profile.2 member
  have after : (Discv5.Copy.RISCV64.retireDecoded site.encoding.width site.instr).run (patch s peer byte) =
      .ok true (patch t peer byte) := by
    simpa only [retireScalar,Discv5.Copy.RISCV64.retireDecoded,scalar] using run.2.2 peer byte outside
  have keep : Discv5.Copy.RISCV64.Kept (patch s peer byte) (patch t peer byte) :=
    ⟨kept.protectedRegisters, kept.tags, kept.effects, kept.counter, kept.choice⟩
  exact .copy (.next site member pc fetched decode after keep (.done _))

private theorem copy_safety_path {p : Placement} {initial s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p initial base enr) (frame : Frame p initial s)
    (sp : s.regs.get? .x2 = some (localStack initial).base)
    {trace : List Discv5.Copy.RISCV64.Access}
    (replay : Discv5.Copy.RISCV64.Retires (childPC base .copy) s trace t)
    (grants : ∀ e ∈ trace, EventGranted p initial base (copyAccess e)) :
    SafeReplay p initial base s (trace.map copyAccess) t ∧
    PeerReplay p initial base s (trace.map copyAccess) t := by
  induction replay with
  | done => exact ⟨.done ⟨stack_at_depth entry (n := 144) (by decide) sp,frame⟩,.done _⟩
  | next site member pc fetch decode retire kept rest ih =>
    have grant := grants _ List.mem_cons_self
    obtain ⟨post,commute⟩ := copy_retirement entry frame member pc retire kept grant
    have stack := (kept.protectedRegisters .x2 rfl).trans sp
    obtain ⟨safe,peers⟩ := ih post stack (fun e seen => grants e (List.mem_cons_of_mem _ seen))
    have first := SafeReplay.singleton
      ⟨stack_at_depth entry (n := 144) (by decide) sp,frame⟩
      ⟨stack_at_depth entry (n := 144) (by decide) stack,post⟩ grant
      (copy_replay entry (.next site member pc fetch decode retire kept (.done _)))
    exact ⟨first.append safe,.next (.copy (.next site member pc fetch decode retire kept (.done _))) commute peers⟩

theorem copy_safety {p : Placement} {initial s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p initial base enr) (frame : Frame p initial s)
    (sp : s.regs.get? .x2 = some (localStack initial).base)
    {trace : List Discv5.Copy.RISCV64.Access}
    (child : Discv5.Copy.RISCV64.Entry (copyPlacement p) (childPC base .copy) s)
    (run : Discv5.Copy.RISCV64.Call (childPC base .copy) s t trace)
    (input : ∀ a, (Discv5.Copy.RISCV64.input s).Contains a → Readable p initial a)
    (output : ∀ a, (Discv5.Copy.RISCV64.output s).Contains a → Writable p initial a) :
    SafeReplay p initial base s (trace.map copyAccess) t ∧
    PeerReplay p initial base s (trace.map copyAccess) t := by
  obtain ⟨fetches,reads,writes,_,_⟩ := RISCV64.discv5_copy.equal.memorySafety _ _ _ _ _ child run
  apply copy_safety_path entry frame sp run.retires
  intro event membership
  refine ⟨?_,?_,?_⟩
  · intro a w fetch j fit
    obtain ⟨span,allowed⟩ := fetches event membership (a,w) fetch
    exact ⟨copy_code_in (span j fit),allowed j fit⟩
  · intro a w read i fit
    unfold copyAccess at read
    obtain ⟨addr,observed,eq⟩ := Option.map_eq_some_iff.mp read
    cases eq
    have single : i = 0 := by omega
    subst i
    obtain ⟨own,allowed⟩ := reads _ (List.mem_filterMap.mpr ⟨event,membership,observed⟩)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] using
      And.intro (input _ own) allowed
  · intro a w write i fit
    unfold copyAccess at write
    obtain ⟨addr,observed,eq⟩ := Option.map_eq_some_iff.mp write
    cases eq
    have single : i = 0 := by omega
    subst i
    obtain ⟨own,allowed⟩ := writes _ (List.mem_filterMap.mpr ⟨event,membership,observed⟩)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] using
      And.intro (output _ own) allowed

end Discv5.NodeAdd.RISCV64
