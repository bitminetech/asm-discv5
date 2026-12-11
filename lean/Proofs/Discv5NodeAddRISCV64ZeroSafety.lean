import Proofs.Discv5NodeAddRISCV64ZeroBoundary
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

private theorem zero_alignment {p : Placement} {s : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) : (childPC base .zero).toNat % 4 = 0 := by
  have below := entry.codeBelow
  have align := entry.alignment
  change (base - 7632#64).toNat % 4 = 0
  rw [BitVec.toNat_sub_of_le (show (7632#64 : Address) ≤ base by change 7632 ≤ base.toNat; omega)]
  change (base.toNat - 7632) % 4 = 0
  omega

private theorem zero_site_facts {site : Site} (member : site ∈ Discv5.Zero.RISCV64.sites) :
    ScalarSupported site.scalar ∧
    (branchOffset site.scalar).toNat % 2 = 0 ∧ site.offset % 2 = 0 ∧
    ValidSite Discv5.Zero.RISCV64.image 16 site ∧
    Discv5.StoreBE.RISCV64.executeLeaf site.instr = executeScalar site.scalar := by
  simp only [Discv5.Zero.RISCV64.sites,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide,by decide,by decide,by (unfold ValidSite; dsimp only; decide +kernel),rfl⟩

private theorem zero_scalar_loans {p : Placement} {initial s : Machine} {base : Address}
    {site : Site} (member : site ∈ Discv5.Zero.RISCV64.sites)
    (jump : JumpAligned (childPC base .zero + BitVec.ofNat 64 site.offset) site.scalar)
    (grant : EventGranted p initial base (zeroAccess (Discv5.Zero.RISCV64.observe
      (childPC base .zero) (Discv5.StoreBE.RISCV64.pointer s) site))) :
    ScalarLoans p initial (put s .nextPC
      (childPC base .zero + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 site.encoding.width))
        (childPC base .zero + BitVec.ofNat 64 site.offset) site.scalar := by
  refine ⟨?_,?_,?_,?_,jump⟩
  · intro a n seen
    simp only [Discv5.Zero.RISCV64.sites,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> contradiction
  · intro a n seen i fit
    simp only [Discv5.Zero.RISCV64.sites,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> try contradiction
    simp only [ScalarWrite, decodeGPR_put_pc] at seen
    change ((s.regs.get? .x10).map (fun v => (v + 0#64,1))) = _ at seen
    cases known : s.regs.get? .x10 with
    | none => simp [known] at seen
    | some v =>
      simp [known] at seen
      obtain ⟨rfl,rfl⟩ := seen
      exact (grant.2.2 v 1 (by simp [zeroAccess,Discv5.Zero.RISCV64.observe,
        Discv5.StoreBE.RISCV64.pointer,known]) i fit).1
  · intro a seen
    simp only [Discv5.Zero.RISCV64.sites,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> contradiction
  · intro _ seen
    simp only [Discv5.Zero.RISCV64.sites,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> try contradiction
    simp only [ScalarWrite, decodeGPR_put_pc] at seen
    change ((s.regs.get? .x10).map (fun v => (v + 0#64,1))) = _ at seen
    cases s.regs.get? .x10 <;> simp at seen

private theorem zero_retirement {p : Placement} {initial s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} {site : Site} (entry : Entry p initial base enr)
    (frame : Frame p initial s) (member : site ∈ Discv5.Zero.RISCV64.sites)
    (pc : s.regs.get? .PC = some (childPC base .zero + BitVec.ofNat 64 site.offset))
    (internal : s.regs.get? .PC ≠ some (resumePC base 204))
    (retired : (Discv5.StoreBE.RISCV64.retireDecoded site.encoding.width site.instr).run s = .ok true t)
    (kept : Discv5.Zero.RISCV64.Kept s t)
    (grant : EventGranted p initial base (zeroAccess (Discv5.Zero.RISCV64.observe
      (childPC base .zero) (Discv5.StoreBE.RISCV64.pointer s) site))) :
    Frame p initial t ∧ ∀ peer byte, PeerOutside p initial base peer →
      NativeStep base (patch s peer byte) (zeroAccess (Discv5.Zero.RISCV64.observe
        (childPC base .zero) (Discv5.StoreBE.RISCV64.pointer s) site)) (patch t peer byte) := by
  obtain ⟨supported,imm,even,geometry,scalar⟩ := zero_site_facts member
  have aligned := zero_alignment entry
  have pcEven : (childPC base .zero + BitVec.ofNat 64 site.offset).toNat % 2 = 0 :=
    aligned_add (by decide) (by omega) (by
      rw [BitVec.toNat_ofNat,Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64)]
      exact even)
  have jump := jump_aligned _ _ pcEven imm
  have run := check_scalar_retirement entry frame pc supported (zero_scalar_loans member jump grant)
    (by simpa only [retireScalar,Discv5.StoreBE.RISCV64.retireDecoded,scalar] using retired)
  refine ⟨run.1,?_⟩
  intro peer byte outside
  have fetched := linked_fetch_patch entry frame outside byte (childCode base .zero)
    (by simp [codeRegions]) aligned (entry.childLoaded .zero) (by unfold childCode Discv5.Zero.RISCV64.code; dsimp only; decide +kernel) geometry pc
  have profile := entry.platform.profile _ (patch_stable frame.1 outside.1 byte).1
  have decode := Discv5.Zero.RISCV64.decoded_with_extensions (patch s peer byte) profile.1 profile.2 member
  have after : (Discv5.StoreBE.RISCV64.retireDecoded site.encoding.width site.instr).run (patch s peer byte) =
      .ok true (patch t peer byte) := by
    simpa only [retireScalar,Discv5.StoreBE.RISCV64.retireDecoded,scalar] using run.2.2 peer byte outside
  have keep : Discv5.Zero.RISCV64.Kept (patch s peer byte) (patch t peer byte) :=
    ⟨kept.regs, kept.tags, kept.effects, kept.counter, kept.choice⟩
  exact .zero (.next site member pc internal fetched decode after keep (.done _))

private theorem zero_safety_path {p : Placement} {initial s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p initial base enr) (frame : Frame p initial s)
    (sp : s.regs.get? .x2 = some (localStack initial).base)
    {trace : List Discv5.Zero.RISCV64.Access}
    (replay : Discv5.Zero.RISCV64.Retires (childPC base .zero) (resumePC base 204) s trace t)
    (grants : ∀ e ∈ trace, EventGranted p initial base (zeroAccess e)) :
    SafeReplay p initial base s (trace.map zeroAccess) t ∧
    PeerReplay p initial base s (trace.map zeroAccess) t := by
  induction replay with
  | done => exact ⟨.done ⟨stack_at_depth entry (n := 144) (by decide) sp,frame⟩,.done _⟩
  | next site member pc internal fetch decode retire kept rest ih =>
    have grant := grants _ List.mem_cons_self
    obtain ⟨post,commute⟩ := zero_retirement entry frame member pc internal retire kept grant
    have stack := (kept.regs .x2 rfl).trans sp
    obtain ⟨safe,peers⟩ := ih post stack (fun e seen => grants e (List.mem_cons_of_mem _ seen))
    have first := SafeReplay.singleton
      ⟨stack_at_depth entry (n := 144) (by decide) sp,frame⟩
      ⟨stack_at_depth entry (n := 144) (by decide) stack,post⟩ grant
      (zero_replay entry (.next site member pc internal fetch decode retire kept (.done _)))
    exact ⟨first.append safe,.next (.zero (.next site member pc internal fetch decode retire kept (.done _))) commute peers⟩

theorem zero_safety {p : Placement} {initial s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p initial base enr) (frame : Frame p initial s)
    (sp : s.regs.get? .x2 = some (localStack initial).base)
    {trace : List Discv5.Zero.RISCV64.Access}
    (child : Discv5.Zero.RISCV64.Entry (zeroPlacement p) p.ordinary (childPC base .zero) s)
    (ra : s.regs.get? .x1 = some (resumePC base 204))
    (run : Discv5.Zero.RISCV64.Completed (childPC base .zero) s t trace)
    (output : ∀ a, (Discv5.Zero.RISCV64.output s).Contains a → Writable p initial a) :
    SafeReplay p initial base s (trace.map zeroAccess) t ∧
    PeerReplay p initial base s (trace.map zeroAccess) t := by
  obtain ⟨grants,_,_⟩ := RISCV64.discv5_zero.equal.memorySafety _ _ _ _ _ _ child run
  have link : Discv5.StoreBE.RISCV64.link s = resumePC base 204 := by
    simp [Discv5.StoreBE.RISCV64.link,ra]
  have replay := run.1
  rw [link] at replay
  apply zero_safety_path entry frame sp replay
  intro event membership
  obtain ⟨_,fetches,writes⟩ := grants event membership
  refine ⟨?_,?_,?_⟩
  · intro a w fetch j fit
    obtain ⟨span,allowed⟩ := fetches (a,w) fetch j fit
    exact ⟨zero_code_in span,allowed⟩
  · intro a w denied
    contradiction
  · intro a w write i fit
    unfold zeroAccess at write
    obtain ⟨addr,observed,eq⟩ := Option.map_eq_some_iff.mp write
    cases eq
    have single : i = 0 := by omega
    subst i
    obtain ⟨own,allowed⟩ := writes _ observed
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] using
      And.intro (output _ own) allowed

end Discv5.NodeAdd.RISCV64
