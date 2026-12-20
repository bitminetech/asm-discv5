import Models.Discv5SetEndpointRISCV64Guarantees
import Models.Discv5SetEndpointRISCV64Replay
import Proofs.Discv5StoreBERISCV64Presence
import Proofs.Discv5SetEndpointRISCV64
import Proofs.RISCV64LinkedFetch

namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Placement view)
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

structure Frame (p : Placement) (initial current : Machine) : Prop where
  stable : Stable p initial current
  outside : ∀ physical, ¬OwnsPhysical p initial physical →
    current.mem[physical.toNat]? = initial.mem[physical.toNat]?
  present : Discv5.RISCV64.RegistersPresent initial current

theorem code_unchanged {p : Placement} {s t : Machine} {base : Address}
    (entry : Entry p s base) (frame : Frame p s t) {a : Address} (inside : Text base a) :
    (view p t).byteAt a = (view p s).byteAt a := by
  have same := frame.outside (p.physical a) (fun ⟨loan, granted, eq⟩ =>
    entry.platform.codeSeparate loan a granted inside eq.symm)
  exact congrArg (fun o : Option (BitVec 8) => o.getD 0) same

theorem caller_loaded {p : Placement} {s t : Machine} {base : Address}
    (entry : Entry p s base) (frame : Frame p s t) : Loaded p t base image := by
  intro i hi
  have own : (callerCode base).Contains (base + BitVec.ofNat 64 i) := by
    apply offset_in_region (entry.textValid (callerCode base) (by simp [codeRegions]))
    simpa [callerCode, image, sites, Discv5.SetEndpoint.Image.riscv64] using hi
  exact (code_unchanged entry frame ⟨callerCode base, by simp [codeRegions], own⟩).trans
    (entry.callerLoaded i hi)

private def sharedEncoding : Discv5.LogDistance.RISCV64.Encoding → Discv5.LoadBE.RISCV64.Encoding
  | .compressed h => .compressed h
  | .base w => .base w

private def sharedSite (site : Site) : Discv5.LoadBE.RISCV64.Site :=
  ⟨site.offset, sharedEncoding site.encoding, site.instr, site.scalar⟩

private instance geometryDecision (i : SiteIndex) :
    Decidable (ValidSite (image.map UInt8.toBitVec) 204 (sharedSite (siteAt i))) := by
  unfold ValidSite
  cases (sharedSite (siteAt i)).encoding <;> infer_instance

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 1000000 in
private theorem site_geometry (i : SiteIndex) : ValidSite (image.map UInt8.toBitVec) 204 (sharedSite (siteAt i)) :=
  (by decide +kernel : ∀ j : SiteIndex, ValidSite (image.map UInt8.toBitVec) 204 (sharedSite (siteAt j))) i

theorem fetch_loaded {p : Placement} {s t : Machine} {base : Address}
    (entry : Entry p s base) (stable : Stable p s t) (loaded : Loaded p t base image)
    (i : SiteIndex) (pc : t.regs.get? .PC = some (sitePC base i)) :
    (fetch ()).run t = .ok (siteAt i).encoding.fetchResult t := by
  have mapped : ImageMapped (view p t) base (image.map UInt8.toBitVec) := by
    intro j fit
    simp only [List.length_map] at fit
    rw [loaded j fit]
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem fit]
  have result := fetch_site (site := sharedSite (siteAt i))
    (entry.textValid (callerCode base) (by simp [codeRegions])) entry.alignment mapped
    (entry.platform.profile t stable.1).1
    (fun a n width span => (entry.platform.fetch t stable a n width
      (fun j hj => ⟨callerCode base,by simp [codeRegions],span j hj⟩)).ordinary) (site_geometry i) pc
  have same : (sharedEncoding (siteAt i).encoding).fetchResult = (siteAt i).encoding.fetchResult := by
    cases (siteAt i).encoding <;> rfl
  exact result.trans (congrArg (fun value => EStateM.Result.ok value t) same)

theorem actual_fetch {p : Placement} {s t : Machine} {base : Address}
    (entry : Entry p s base) (frame : Frame p s t) (i : SiteIndex)
    (pc : t.regs.get? .PC = some (sitePC base i)) :
    (fetch ()).run t = .ok (siteAt i).encoding.fetchResult t :=
  fetch_loaded entry frame.stable (caller_loaded entry frame) i pc

theorem caller_granules_granted {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (i : SiteIndex) {g : Address × Nat}
    (member : g ∈ Discv5.LogDistance.RISCV64.granulesAt (sitePC base i) (siteAt i).encoding) :
    ∀ j < g.2, let a := g.1 + BitVec.ofNat 64 j
      Text base a ∧ p.executable a ∧ p.ordinary (p.physical a) := by
  have same : Discv5.LoadBE.RISCV64.granulesAt (sitePC base i) (sharedSite (siteAt i)).encoding =
      Discv5.LogDistance.RISCV64.granulesAt (sitePC base i) (siteAt i).encoding := by
    cases h : (siteAt i).encoding <;> simp [sharedSite,sharedEncoding,h,
      Discv5.LoadBE.RISCV64.granulesAt,Discv5.LogDistance.RISCV64.granulesAt]
  have member' : g ∈ Discv5.LoadBE.RISCV64.granulesAt
      (base + BitVec.ofNat 64 (sharedSite (siteAt i)).offset) (sharedSite (siteAt i)).encoding := by
    change g ∈ Discv5.LoadBE.RISCV64.granulesAt (sitePC base i) (sharedSite (siteAt i)).encoding
    rw [same]
    exact member
  have span := covered_granules (entry.textValid (callerCode base) (by simp [codeRegions]))
    entry.alignment (site_geometry i) member'
  intro j hj
  have text : Text base (g.1 + BitVec.ofNat 64 j) :=
    ⟨callerCode base,by simp [codeRegions],span j hj⟩
  exact ⟨text,entry.platform.execGrant _ text⟩

end Discv5.SetEndpoint.RISCV64
