import Models.Discv5HandleMessageRISCV64Replay
import Proofs.Discv5HandleMessageRISCV64Decode
import Proofs.Discv5BucketRISCV64Execute

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

abbrev SiteIndex := Fin 110
def siteAt (i : SiteIndex) : Site := sites[i.val]
def sitePC (base : Address) (i : SiteIndex) : Address := base + BitVec.ofNat 64 (siteAt i).offset

def sharedEncoding : Discv5.LogDistance.RISCV64.Encoding → Discv5.LoadBE.RISCV64.Encoding
  | .compressed h => .compressed h
  | .base w => .base w

def sharedSite (site : Site) : Discv5.LoadBE.RISCV64.Site :=
  ⟨site.offset, sharedEncoding site.encoding, site.instr, site.scalar⟩

private instance geometryDecision (b : Binary) (i : SiteIndex) :
    Decidable (ValidSite (imageBytes b) 316 (sharedSite (siteAt i))) := by
  unfold ValidSite
  cases (sharedSite (siteAt i)).encoding <;> infer_instance

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 1000000 in
theorem site_geometry (b : Binary) (i : SiteIndex) (fixed : i.val ≠ 44) :
    ValidSite (imageBytes b) 316 (sharedSite (siteAt i)) := by
  cases b
  · exact (by decide +kernel : ∀ j : SiteIndex, j.val ≠ 44 →
      ValidSite (imageBytes .runner) 316 (sharedSite (siteAt j))) i fixed
  · exact (by decide +kernel : ∀ j : SiteIndex, j.val ≠ 44 →
      ValidSite (imageBytes .node) 316 (sharedSite (siteAt j))) i fixed

theorem site_mem (i : SiteIndex) : siteAt i ∈ sites := List.getElem_mem i.isLt

theorem ready_after_save {p : Placement} {s t : Machine} {base : Address}
    (entry : SaveEntry p s base) (frame : Frame p s t) : Ready p t base (link s) := by
  obtain ⟨zc,pads⟩ := entry.profile t frame.stable
  refine ⟨entry.callerValid,entry.alignment,entry.outside,?_,zc,pads,entry.fetchRam t frame.stable⟩
  obtain ⟨b,loaded⟩ := entry.callerLoaded
  refine ⟨b,?_⟩
  intro i hi
  have own : (callerCode base).Contains (base + BitVec.ofNat 64 i) := by
    apply offset_in_region entry.callerValid
    have len : (imageBytes b).length = 314 := by cases b <;> decide
    rw [len] at hi
    exact Nat.lt_trans hi (by decide : 314 < 316)
  have eq := frame.outside (p.physical (base + BitVec.ofNat 64 i))
    (fun ⟨loan, granted, eq⟩ => entry.disjoint _ loan own granted eq)
  exact (congrArg (fun o : Option (BitVec 8) => o.getD 0) eq).trans (loaded i hi)

theorem fetch_loaded {p : Placement} {s : Machine} {base stop : Address}
    (entry : Ready p s base stop) (i : SiteIndex)
    (pc : s.regs.get? .PC = some (sitePC base i)) (fixed : i.val ≠ 44) :
    (fetch ()).run s = .ok (siteAt i).encoding.fetchResult s := by
  obtain ⟨b,loaded⟩ := entry.loaded
  have result := fetch_site (site := sharedSite (siteAt i)) entry.valid entry.alignment
    loaded entry.compressed entry.fetchRam (site_geometry b i fixed) pc
  have same : (sharedEncoding (siteAt i).encoding).fetchResult = (siteAt i).encoding.fetchResult := by
    cases (siteAt i).encoding <;> rfl
  exact result.trans (congrArg (fun value => EStateM.Result.ok value s) same)

theorem BodyReplay.append {base stop : Address} {s t u : Machine} {head tail : List Access}
    (a : BodyReplay base stop s head t) (b : BodyReplay base stop t tail u) :
    BodyReplay base stop s (head ++ tail) u := by
  induction a with
  | done => exact b
  | next site member pc inside fetched decoded retired _ ih =>
    exact .next site member pc inside fetched decoded retired (ih b)

theorem retire_at {place : Placement} {s updated : Machine} {base stop : Address}
    (entry : Ready place s base stop) (i : SiteIndex)
    (pc : s.regs.get? .PC = some (sitePC base i))
    (effect : (executeScalar (siteAt i).scalar).run
      (put s .nextPC (sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width)) =
        .ok (.Retire_Success ()) updated)
    {resumeAt : Address} (nextPc : updated.regs.get? .nextPC = some resumeAt)
    (fixed : i.val ≠ 44 := by decide) :
    BodyReplay base stop s [observed s (sitePC base i) (siteAt i)] (put updated .PC resumeAt) := by
  have member := site_mem i
  have native : (retireDecoded (siteAt i).encoding.width (siteAt i).instr).run s =
      .ok true (put updated .PC resumeAt) := by
    have get_pc : (get_arch_pc ()).run s = .ok (sitePC base i) s := run_read s .PC _ pc
    simp only [retireDecoded, run_bind, get_pc, run_next_pc, scalar_of_site member, effect,
      run_tick _ _ nextPc, run_pure]
  have away : sitePC base i ≠ stop := by
    intro eq
    apply entry.outside
    rw [← eq]
    apply offset_in_region entry.valid
    have bound := (site_geometry .runner i fixed).2.1
    change (siteAt i).offset + 2 ≤ 316 at bound
    change (siteAt i).offset < 316
    omega
  have ok : (siteAt i).offset ≠ 128 :=
    (show ∀ k : SiteIndex, k.val ≠ 44 → (siteAt k).offset ≠ 128 from by decide +kernel) i fixed
  exact .next _ (.inl ⟨member,ok⟩) pc away (fetch_loaded entry i pc fixed)
    (decode_site s entry.compressed entry.landingPads member) native (.done _)

end Discv5.HandleMessage.RISCV64
