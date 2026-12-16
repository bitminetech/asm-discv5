import Models.Discv5CandidateInsertRISCV64Boundary
import Proofs.Discv5CandidateInsertRISCV64
import Proofs.RISCV64LinkedFetch

namespace Discv5.CandidateInsert.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view)

set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

def OwnsPhysical (p : Placement) (s : Machine) (physical : Address) : Prop :=
  ∃ a, Writable s a ∧ p.physical a = physical

structure Frame (p : Placement) (s t : Machine) : Prop where
  stable : Stable p s t
  outside : ∀ a, ¬OwnsPhysical p s a → t.mem[a.toNat]? = s.mem[a.toNat]?
  a3 : t.regs.get? .x13 = s.regs.get? .x13
  a4 : t.regs.get? .x14 = s.regs.get? .x14

theorem code_listed (base : Address) : code base ∈ text base := List.mem_cons_self ..

theorem child_code_listed (base : Address) (callee : Callee) : childCode base callee ∈ text base := by
  apply List.mem_cons_of_mem
  apply List.mem_map.mpr
  refine ⟨callee, ?_, rfl⟩
  cases callee <;> decide

theorem code_byte_preserved {p : Placement} {s t : Machine} {base : Address} {a : Address}
    (entry : Entry p s base) (frame : Frame p s t) (inside : InputCode base a) :
    (view p t).byteAt a = (view p s).byteAt a := by
  apply congrArg (fun value : Option (BitVec 8) => value.getD 0)
  apply frame.outside
  rintro ⟨addr, writable, same⟩
  exact entry.platform.codeSeparate addr a writable inside same

private theorem caller_loaded {p : Placement} {s t : Machine} {base : Address}
    (entry : Entry p s base) (frame : Frame p s t) :
    ImageMapped (view p t) base (image.map UInt8.toBitVec) := by
  intro i fit
  simp only [List.length_map] at fit
  have insideImage : i < executableExtent := by
    have length : image.length ≤ executableExtent := by decide +kernel
    omega
  have inCode : InputCode base (base + BitVec.ofNat 64 i) :=
    ⟨code base, code_listed base, offset_in_region (entry.textValid _ (code_listed base)) insideImage⟩
  rw [code_byte_preserved entry frame inCode, entry.loaded i fit]
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem fit]

private def sharedEncoding : Encoding → Discv5.LoadBE.RISCV64.Encoding
  | .compressed h => .compressed h
  | .base w => .base w

private def sharedSite (site : Site) : Discv5.LoadBE.RISCV64.Site :=
  ⟨site.offset, sharedEncoding site.encoding, site.instr, site.scalar⟩

private instance geometryDecision (i : SiteIndex) :
    Decidable (ValidSite (image.map UInt8.toBitVec) executableExtent (sharedSite (siteAt i))) := by
  unfold ValidSite
  cases (sharedSite (siteAt i)).encoding <;> infer_instance

private theorem geometry (i : SiteIndex) :
    ValidSite (image.map UInt8.toBitVec) executableExtent (sharedSite (siteAt i)) :=
  (by decide +kernel : ∀ j : SiteIndex,
    ValidSite (image.map UInt8.toBitVec) executableExtent (sharedSite (siteAt j))) i

theorem fetched {p : Placement} {s t : Machine} {base : Address}
    (entry : Entry p s base) (frame : Frame p s t) (i : SiteIndex)
    (pc : t.regs.get? .PC = some (sitePC base i)) :
    (fetch ()).run t = .ok (siteAt i).encoding.fetchResult t := by
  have result := fetch_site (site := sharedSite (siteAt i)) (entry.textValid _ (code_listed base))
    entry.alignment (caller_loaded entry frame) (entry.platform.profile t frame.stable.1).1
    (fun a n width span => (entry.platform.fetchRam t frame.stable a n width
      ⟨code base, code_listed base, span⟩).ordinary) (geometry i) pc
  have same : (sharedEncoding (siteAt i).encoding).fetchResult = (siteAt i).encoding.fetchResult := by
    cases (siteAt i).encoding <;> rfl
  exact result.trans (congrArg (fun value => EStateM.Result.ok value t) same)

theorem actual_decoded {p : Placement} {s t : Machine} {base : Address}
    (entry : Entry p s base) (frame : Frame p s t) (i : SiteIndex) :
    (siteAt i).encoding.decode.run t = .ok (siteAt i).instr t := by
  obtain ⟨compressed, landingPads, mul, zmmul⟩ := entry.platform.profile t frame.stable.1
  exact decoded t compressed mul zmmul landingPads (listed i)

end Discv5.CandidateInsert.RISCV64
