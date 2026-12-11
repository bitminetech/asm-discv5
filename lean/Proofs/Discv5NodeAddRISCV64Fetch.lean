import Models.Discv5NodeAddRISCV64Platform
import Proofs.RISCV64LinkedFetch

namespace Discv5.NodeAdd.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Placement view)
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

theorem code_unchanged {p : Placement} {s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr}
    (entry : Entry p s base enr) (frame : Frame p s t) {a : Address} (inside : Text base a) :
    (view p t).byteAt a = (view p s).byteAt a := by
  have same := frame.2 (p.physical a) (fun ⟨loan, granted, eq⟩ =>
    entry.platform.codeSeparate loan a granted inside eq)
  exact congrArg (fun o : Option (BitVec 8) => o.getD 0) same

theorem caller_loaded {p : Placement} {s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr}
    (entry : Entry p s base enr) (frame : Frame p s t) : Loaded p t base linkedBytes := by
  intro i hi
  have own : (callerCode base).Contains (base + BitVec.ofNat 64 i) := by
    apply offset_in_region (entry.textValid (callerCode base) (by simp [codeRegions]))
    have len : linkedBytes.length = 354 := by decide +kernel
    rw [len] at hi
    change i < 356
    omega
  exact (code_unchanged entry frame ⟨callerCode base, by simp [codeRegions], own⟩).trans
    (entry.callerLoaded i hi)

abbrev SiteIndex := Fin sites.length
def siteAt (i : SiteIndex) : Site := sites[i.val]
def sitePC (base : Address) (i : SiteIndex) : Address := base + BitVec.ofNat 64 (siteAt i).offset

private def sharedEncoding : Discv5.LogDistance.RISCV64.Encoding → Discv5.LoadBE.RISCV64.Encoding
  | .compressed h => .compressed h
  | .base w => .base w

private def sharedSite (site : Site) : Discv5.LoadBE.RISCV64.Site :=
  ⟨site.offset, sharedEncoding site.encoding, site.instr, site.scalar⟩

private instance geometryDecision (i : SiteIndex) :
    Decidable (ValidSite linkedBytes 356 (sharedSite (siteAt i))) := by
  unfold ValidSite
  cases (sharedSite (siteAt i)).encoding <;> infer_instance

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 1000000 in
private theorem site_geometry (i : SiteIndex) : ValidSite linkedBytes 356 (sharedSite (siteAt i)) :=
  (by decide +kernel : ∀ j : SiteIndex, ValidSite linkedBytes 356 (sharedSite (siteAt j))) i

theorem fetch_loaded {p : Placement} {s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr}
    (entry : Entry p s base enr) (stable : Stable p s t) (loaded : Loaded p t base linkedBytes)
    (i : SiteIndex) (pc : t.regs.get? .PC = some (sitePC base i)) :
    (fetch ()).run t = .ok (siteAt i).encoding.fetchResult t := by
  have result := fetch_site (site := sharedSite (siteAt i))
    (entry.textValid (callerCode base) (by simp [codeRegions])) entry.alignment loaded
    (entry.platform.profile t stable.1).1
    (fun a n width span => (entry.platform.fetchRAM t stable a n width
      (fun j hj => ⟨callerCode base,by simp [codeRegions],span j hj⟩)).ordinary) (site_geometry i) pc
  have same : (sharedEncoding (siteAt i).encoding).fetchResult = (siteAt i).encoding.fetchResult := by
    cases (siteAt i).encoding <;> rfl
  exact result.trans (congrArg (fun value => EStateM.Result.ok value t) same)

theorem actual_fetch {p : Placement} {s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr}
    (entry : Entry p s base enr) (frame : Frame p s t) (i : SiteIndex)
    (pc : t.regs.get? .PC = some (sitePC base i)) :
    (fetch ()).run t = .ok (siteAt i).encoding.fetchResult t :=
  fetch_loaded entry frame.1 (caller_loaded entry frame) i pc

theorem caller_granules_granted {p : Placement} {s : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr}
    (entry : Entry p s base enr) (i : SiteIndex) {g : Address × Nat}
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

end Discv5.NodeAdd.RISCV64
