import Proofs.Discv5SetEndpointRISCV64SitePeer
import Proofs.Discv5SetEndpointRISCV64ExactTrace

namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.StoreBE.RISCV64 (patchRAM)
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

private abbrev copyBase (base : Address) := Discv5.EntrySet.RISCV64.copyPC (entrySetPC base)
private abbrev copyEvent (e : Discv5.Copy.RISCV64.Access) : Event := .entrySet (Discv5.EntrySet.RISCV64.copyAccess e)

private def liftSite (site : Discv5.LoadBE.RISCV64.Site) : Discv5.LogDistance.RISCV64.Site :=
  ⟨site.offset, (match site.encoding with | .compressed half => .compressed half | .base word => .base word),
    site.instr, site.scalar⟩

private theorem copy_geometry {site : Discv5.LoadBE.RISCV64.Site} (member : site ∈ Discv5.Copy.RISCV64.sites) :
    ValidSite Discv5.Copy.RISCV64.imageBytes Discv5.Copy.Image.riscv64.length site := by
  simp only [Discv5.Copy.RISCV64.sites,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> unfold ValidSite <;> dsimp only <;> decide +kernel

private theorem copy_fetch_patch {p : Placement} {initial s : Machine} {base peer : Address} {byte : BitVec 8}
    {site : Discv5.LoadBE.RISCV64.Site} (member : site ∈ Discv5.Copy.RISCV64.sites)
    (entry : Entry p initial base) (frame : Frame p initial s)
    (outside : PeerOutside p initial base peer)
    (pc : s.regs.get? .PC = some (copyBase base + BitVec.ofNat 64 site.offset)) :
    (fetch ()).run (patchRAM s peer byte) = .ok site.encoding.fetchResult (patchRAM s peer byte) := by
  let u := patchRAM s peer byte
  have stable : Stable p initial u := patch_stable frame.stable outside.1
  have valid := entry.textValid (copyCode base) (by simp [codeRegions])
  have mapped : ImageMapped (view p u) (copyBase base) Discv5.Copy.RISCV64.imageBytes := by
    intro j fit
    simp only [Discv5.Copy.RISCV64.imageBytes,List.length_map] at fit
    have inside : Text base (copyBase base + BitVec.ofNat 64 j) := by
      exact ⟨copyCode base,by simp [codeRegions],offset_in_region valid fit⟩
    change (view p (patchRAM s peer byte)).byteAt _ = _
    rw [patch_protected_byte outside (.inl inside),code_unchanged entry frame inside,entry.copyLoaded j fit]
    simp [Discv5.Copy.RISCV64.imageBytes,List.getElem!_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem fit]
  exact fetch_site (site := site) valid (child_text_alignment entry).2.2 mapped
    (entry.platform.profile u stable.1).1
    (fun a n width span => (entry.platform.fetch u stable a n width
      (fun j hj => ⟨copyCode base,by simp [codeRegions],span j hj⟩)).ordinary) (copy_geometry member) pc

private theorem copy_site_supported {site : Discv5.LoadBE.RISCV64.Site} (member : site ∈ Discv5.Copy.RISCV64.sites) :
    ScalarSupported site.scalar := by
  simp only [Discv5.Copy.RISCV64.sites,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem copy_site_expanded {site : Discv5.LoadBE.RISCV64.Site} (member : site ∈ Discv5.Copy.RISCV64.sites) :
    execute site.instr = executeScalar site.scalar := by
  simp only [Discv5.Copy.RISCV64.sites,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem copy_scalar_grants {p : Placement} {initial s : Machine} {base : Address}
    {site : Discv5.LoadBE.RISCV64.Site} (member : site ∈ Discv5.Copy.RISCV64.sites)
    (entry : Entry p initial base)
    (grant : EventGranted p initial base (copyEvent (Discv5.Copy.RISCV64.observe
      (copyBase base + BitVec.ofNat 64 site.offset) site (Discv5.Copy.RISCV64.pointer s) (Discv5.Copy.RISCV64.sourcePointer s)))) :
    ScalarGrants p initial s base (copyBase base + BitVec.ofNat 64 site.offset) site.scalar := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro a n seen j fit
    simp only [Discv5.Copy.RISCV64.sites,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try contradiction
    case inr.inl =>
      change ((s.regs.get? .x11).map (fun v => (v + 0#64,1))) = _ at seen
      cases known : s.regs.get? .x11 with
      | none => simp [known] at seen
      | some v =>
        simp [known] at seen
        obtain ⟨rfl,rfl⟩ := seen
        exact (grant.2.1 v 1 (by simp [copyEvent,Discv5.EntrySet.RISCV64.copyAccess,Discv5.Copy.RISCV64.observe,Discv5.Copy.RISCV64.pointer,Discv5.Copy.RISCV64.sourcePointer,known]) j fit).1
  · intro a n seen j fit
    simp only [Discv5.Copy.RISCV64.sites,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try contradiction
    case inr.inr.inl =>
      change ((s.regs.get? .x10).map (fun v => (v + 0#64,1))) = _ at seen
      cases known : s.regs.get? .x10 with
      | none => simp [known] at seen
      | some v =>
        simp [known] at seen
        obtain ⟨rfl,rfl⟩ := seen
        exact (grant.2.2 v 1 (by simp [copyEvent,Discv5.EntrySet.RISCV64.copyAccess,Discv5.Copy.RISCV64.observe,Discv5.Copy.RISCV64.pointer,Discv5.Copy.RISCV64.sourcePointer,known]) j fit).1
  · intro a seen
    simp only [Discv5.Copy.RISCV64.sites,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try contradiction
    case inr.inl =>
      change ((s.regs.get? .x11).map (fun v => (v + 0#64,1))) = _ at seen
      cases s.regs.get? .x11 <;> simp at seen
  · intro a seen
    simp only [Discv5.Copy.RISCV64.sites,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try contradiction
    case inr.inr.inl =>
      change ((s.regs.get? .x10).map (fun v => (v + 0#64,1))) = _ at seen
      cases s.regs.get? .x10 <;> simp at seen
  · have aligned : (copyBase base).toNat % 4 = 0 := (child_text_alignment entry).2.2
    simp only [Discv5.Copy.RISCV64.sites,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try trivial
    all_goals
      apply halfword_aligned_of_toNat
      refine aligned_add (by decide) (aligned_add (by decide) (by omega) (by decide)) (by decide)

private theorem copy_site_result {p : Placement} {initial s u : Machine} {base : Address}
    {site : Discv5.LoadBE.RISCV64.Site} (member : site ∈ Discv5.Copy.RISCV64.sites)
    (entry : Entry p initial base) (frame : Frame p initial s)
    (pc : s.regs.get? .PC = some (copyBase base + BitVec.ofNat 64 site.offset))
    (retired : (Discv5.Copy.RISCV64.retireDecoded site.encoding.width site.instr).run s = .ok true u)
    (grant : EventGranted p initial base (copyEvent (Discv5.Copy.RISCV64.observe
      (copyBase base + BitVec.ofNat 64 site.offset) site (Discv5.Copy.RISCV64.pointer s) (Discv5.Copy.RISCV64.sourcePointer s)))) :
    SiteResult p initial s u base (liftSite site) := by
  let checked := liftSite site
  have same : retireDecoded checked.encoding.width checked.instr =
    Discv5.Copy.RISCV64.retireDecoded site.encoding.width site.instr := by
    have width : checked.encoding.width = site.encoding.width := by cases h : site.encoding <;> simp [checked,liftSite,h] <;> rfl
    simp only [width,retireDecoded,Discv5.Copy.RISCV64.retireDecoded]
    change _ = _
    rw [show checked.instr = site.instr from rfl,copy_execute member]
    rfl
  exact retire_site_result entry frame pc (copy_site_supported member) (same ▸ retired)
    (copy_site_expanded member) (copy_scalar_grants member entry grant)

theorem copy_retires_frame {p : Placement} {initial s t : Machine} {base : Address}
    {trace : List Discv5.Copy.RISCV64.Access}
    (entry : Entry p initial base) (frame : Frame p initial s)
    (run : Discv5.Copy.RISCV64.Retires (copyBase base) s trace t)
    (grants : ∀ e ∈ trace, EventGranted p initial base (copyEvent e)) : Frame p initial t := by
  induction run with
  | done => exact frame
  | next site member pc fetched decoded retired kept rest ih =>
    have result := copy_site_result member entry frame pc retired (grants _ List.mem_cons_self)
    exact ih result.frame (fun e mem => grants e (List.mem_cons_of_mem _ mem))

theorem copy_retires_patch {p : Placement} {initial s t : Machine} {base peer stop : Address} {byte : BitVec 8}
    {trace : List Discv5.Copy.RISCV64.Access}
    (entry : Entry p initial base) (frame : Frame p initial s) (outside : PeerOutside p initial base peer)
    (run : Discv5.Copy.RISCV64.Retires (copyBase base) s trace t)
    (grants : ∀ e ∈ trace, EventGranted p initial base (copyEvent e)) :
    Discv5.Copy.RISCV64.Retires (copyBase base) (patchRAM s peer byte) trace (patchRAM t peer byte) ∧
    Frame p initial t ∧
    ∀ n u, n ≤ trace.length → NativeRun stop s n u →
      Discv5.Copy.RISCV64.Retires (copyBase base) (patchRAM u peer byte) (trace.drop n) (patchRAM t peer byte) := by
  induction run with
  | done =>
    refine ⟨.done _,frame,?_⟩
    intro n u fit part
    have zero : n = 0 := by simp at fit; omega
    subst n
    cases part with | done => exact .done _
  | @next s u t tail site member pc fetched decoded retired kept rest ih =>
    let checked := liftSite site
    have same : retireDecoded checked.encoding.width checked.instr =
        Discv5.Copy.RISCV64.retireDecoded site.encoding.width site.instr := by
      have width : checked.encoding.width = site.encoding.width := by cases h : site.encoding <;> simp [checked,liftSite,h] <;> rfl
      simp only [width,retireDecoded,Discv5.Copy.RISCV64.retireDecoded]
      change _ = _
      rw [show checked.instr = site.instr from rfl,copy_execute member]
      rfl
    have result := retire_site_result entry frame pc (copy_site_supported member) (same ▸ retired)
      (copy_site_expanded member) (copy_scalar_grants member entry (grants _ List.mem_cons_self))
    obtain ⟨tailPatched,terminal,cut⟩ := ih result.frame (fun e mem => grants e (List.mem_cons_of_mem _ mem))
    have live := patch_stable (byte := byte) frame.stable outside.1
    have zca := entry.platform.profile (patchRAM s peer byte) live.1
    have fetch := copy_fetch_patch (byte := byte) member entry frame outside pc
    have decode := Discv5.Copy.RISCV64.decoded_with_extensions _ zca.1 zca.2.1 member
    have step := result.patch peer byte outside
    rw [same] at step
    have keptPatch : Discv5.Copy.RISCV64.Kept (patchRAM s peer byte) (patchRAM u peer byte) :=
      ⟨kept.protectedRegisters,kept.tags,kept.effects,kept.counter,kept.choice⟩
    have full := Discv5.Copy.RISCV64.Retires.next (before := patchRAM s peer byte) site member pc fetch decode step keptPatch tailPatched
    refine ⟨full,terminal,?_⟩
    intro n middle bound part
    cases part with
    | done => exact full
    | next _ native tail =>
      have head := copy_native (Discv5.Copy.RISCV64.Retires.next site member pc fetched decoded retired kept (.done _))
      cases head with
      | next observed finished =>
        cases finished
        have sameState := observed.deterministic native
        subst_vars
        apply cut
        · simpa only [List.length_cons,Nat.succ_le_succ_iff] using bound
        · exact tail

end Discv5.SetEndpoint.RISCV64
