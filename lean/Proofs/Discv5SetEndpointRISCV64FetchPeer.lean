import Proofs.Discv5SetEndpointRISCV64DataPeer
import Proofs.Discv5SetEndpointRISCV64ChildBoundary

namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.StoreBE.RISCV64 (patchRAM)
set_option maxRecDepth 1000000
set_option maxHeartbeats 60000000

theorem caller_fetch_patch {p : Placement} {initial s : Machine} {base peer : Address} {byte : BitVec 8}
    (entry : Entry p initial base) (frame : Frame p initial s)
    (outside : PeerOutside p initial base peer) (i : SiteIndex)
    (pc : s.regs.get? .PC = some (sitePC base i)) :
    (fetch ()).run (patchRAM s peer byte) = .ok (siteAt i).encoding.fetchResult (patchRAM s peer byte) := by
  apply fetch_loaded entry (patch_stable frame.stable outside.1) _ i pc
  intro j fit
  have inside : Text base (base + BitVec.ofNat 64 j) := by
    refine ⟨callerCode base,by simp [codeRegions],?_⟩
    apply offset_in_region (entry.textValid (callerCode base) (by simp [codeRegions]))
    simpa [callerCode,show image.length = 204 by decide +kernel] using fit
  exact (patch_protected_byte outside (.inl inside)).trans (caller_loaded entry frame j fit)

private def sharedSite (site : Site) : Discv5.LoadBE.RISCV64.Site :=
  ⟨site.offset, (match site.encoding with | .compressed half => .compressed half | .base word => .base word),
    site.instr, site.scalar⟩

private instance entrySiteGeometryDecidable (i : Discv5.EntrySet.RISCV64.SiteIndex) :
    Decidable (ValidSite (Discv5.EntrySet.Image.riscv64.map UInt8.toBitVec) 256
      (sharedSite (Discv5.EntrySet.RISCV64.siteAt i))) := by
  unfold ValidSite
  cases (sharedSite (Discv5.EntrySet.RISCV64.siteAt i)).encoding <;> infer_instance

private theorem entrySiteGeometry (i : Discv5.EntrySet.RISCV64.SiteIndex) :
    ValidSite (Discv5.EntrySet.Image.riscv64.map UInt8.toBitVec) 256
      (sharedSite (Discv5.EntrySet.RISCV64.siteAt i)) :=
  (by decide +kernel : ∀ j : Discv5.EntrySet.RISCV64.SiteIndex,
    ValidSite (Discv5.EntrySet.Image.riscv64.map UInt8.toBitVec) 256
      (sharedSite (Discv5.EntrySet.RISCV64.siteAt j))) i

theorem entry_fetch_patch {p : Placement} {initial s : Machine} {base peer : Address} {byte : BitVec 8}
    (entry : Entry p initial base) (frame : Frame p initial s)
    (outside : PeerOutside p initial base peer) (i : Discv5.EntrySet.RISCV64.SiteIndex)
    (pc : s.regs.get? .PC = some (Discv5.EntrySet.RISCV64.sitePC (entrySetPC base) i)) :
    (fetch ()).run (patchRAM s peer byte) =
      .ok (Discv5.EntrySet.RISCV64.siteAt i).encoding.fetchResult (patchRAM s peer byte) := by
  let u := patchRAM s peer byte
  have stable : Stable p initial u := patch_stable frame.stable outside.1
  have valid := entry.textValid (entryCode base) (by simp [codeRegions])
  have mapped : ImageMapped (view p u) (entrySetPC base)
      (Discv5.EntrySet.Image.riscv64.map UInt8.toBitVec) := by
    intro j fit
    simp only [List.length_map] at fit
    have inside : Text base (entrySetPC base + BitVec.ofNat 64 j) := by
      refine ⟨entryCode base,by simp [codeRegions],?_⟩
      apply offset_in_region valid
      have len : Discv5.EntrySet.Image.riscv64.length = 254 := by decide +kernel
      simp only [entryCode, len] at fit ⊢
      omega
    change (view p (patchRAM s peer byte)).byteAt _ = _
    rw [patch_protected_byte outside (.inl inside),code_unchanged entry frame inside,entry.entryLoaded j fit]
    simp [List.getElem!_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem fit]
  have aligned : (entrySetPC base).toNat % 4 = 0 := by
    rw [entry_pc_nat entry]
    have a := entry.alignment
    have enough := entry.below
    omega
  have result := fetch_site (site := sharedSite (Discv5.EntrySet.RISCV64.siteAt i)) valid aligned mapped
    (entry.platform.profile u stable.1).1
    (fun a n width span => (entry.platform.fetch u stable a n width
      (fun j hj => ⟨entryCode base,by simp [codeRegions],span j hj⟩)).ordinary)
    (entrySiteGeometry i) pc
  have same : (sharedSite (Discv5.EntrySet.RISCV64.siteAt i)).encoding.fetchResult =
      (Discv5.EntrySet.RISCV64.siteAt i).encoding.fetchResult := by
    cases h : (Discv5.EntrySet.RISCV64.siteAt i).encoding <;> simp [sharedSite,h] <;> rfl
  exact result.trans (congrArg (fun v => EStateM.Result.ok v u) same)

end Discv5.SetEndpoint.RISCV64
