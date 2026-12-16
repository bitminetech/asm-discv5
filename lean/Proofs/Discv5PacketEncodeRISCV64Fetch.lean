import Proofs.Discv5PacketEncodeRISCV64Decode
import Proofs.Discv5BucketRISCV64Execute
import Proofs.Discv5BucketRISCV64Fetch
import Proofs.RISCV64LinkedFetch

noncomputable section

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.Bucket.RISCV64 (OrdinaryWordWrite)

/-- The last compressed instruction is fetched from a four-byte aligned
granule. The two additional mapped bytes have no prescribed contents. -/
def callerCode (base : Address) : Region := ⟨base,536⟩

structure Ready (linked : LinkedImage) (p : Placement) (s : Machine) (base stop : Address) : Prop where
  valid : (callerCode base).Valid
  alignment : base.toNat % 4 = 0
  outside : ¬(callerCode base).Contains stop
  loaded : ImageMapped (view p s) base (image linked)
  compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s
  landingPads : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s
  fetchRam : ∀ a width, (width = 2 ∨ width = 4) → Span (callerCode base) a width →
    OrdinaryRead (view p s) s a width (.InstructionFetch ())

def retireDecoded (width : Nat) (i : instruction) : SailM Bool := do
  let pc ← get_arch_pc ()
  set_next_pc (pc + BitVec.ofNat 64 width)
  match ← execute i with
  | .Retire_Success () =>
    tick_pc ()
    pure true
  | _ => pure false

inductive BodyReplay (linked : LinkedImage) (base stop : Address) : Machine → List (Machine × Site) → Machine → Prop where
  | done (s : Machine) : BodyReplay linked base stop s [] s
  | next {s t u : Machine} {tail : List (Machine × Site)} (site : Site) (member : site ∈ sites linked)
      (pc : s.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset))
      (inside : base + BitVec.ofNat 64 site.offset ≠ stop)
      (fetched : (LeanRV64D.Functions.fetch ()).run s = .ok site.encoding.fetchResult s)
      (decoded : site.encoding.decode.run s = .ok site.instr s)
      (retired : (retireDecoded site.encoding.width site.instr).run s = .ok true t)
      (rest : BodyReplay linked base stop t tail u) :
    BodyReplay linked base stop s ((s,site) :: tail) u

open Discv5.NodeFind.RISCV64 (executeScalar)

variable {linked : LinkedImage}

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

abbrev SiteIndex := Fin 176
def siteAt (linked : LinkedImage) (i : SiteIndex) : Site :=
  (sites linked)[i.val]'i.isLt
def sitePC (linked : LinkedImage) (base : Address) (i : SiteIndex) : Address := base + BitVec.ofNat 64 (siteAt linked i).offset

private def sharedEncoding : Discv5.LogDistance.RISCV64.Encoding → Discv5.LoadBE.RISCV64.Encoding
  | .compressed h => .compressed h
  | .base w => .base w

private def sharedSite (site : Site) : Discv5.LoadBE.RISCV64.Site :=
  ⟨site.offset, sharedEncoding site.encoding, site.instr, site.scalar⟩

private instance geometryDecision (linked : LinkedImage) (i : SiteIndex) :
    Decidable (ValidSite (image linked) 536 (sharedSite (siteAt linked i))) := by
  unfold ValidSite
  cases (sharedSite (siteAt linked i)).encoding <;> infer_instance

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 1000000 in
private theorem site_geometry (linked : LinkedImage) (i : SiteIndex) : ValidSite (image linked) 536 (sharedSite (siteAt linked i)) :=
  by
    cases linked
    · exact (by decide +kernel : ∀ j : SiteIndex, ValidSite (image .runner) 536 (sharedSite (siteAt .runner j))) i
    · exact (by decide +kernel : ∀ j : SiteIndex, ValidSite (image .node) 536 (sharedSite (siteAt .node j))) i

theorem site_mem (linked : LinkedImage) (i : SiteIndex) : siteAt linked i ∈ sites linked := List.getElem_mem i.isLt

theorem fetch_loaded {p : Placement} {s : Machine} {base stop : Address}
    (entry : Ready linked p s base stop) (i : SiteIndex)
    (pc : s.regs.get? .PC = some (sitePC linked base i)) :
    (fetch ()).run s = .ok (siteAt linked i).encoding.fetchResult s := by
  have result := fetch_site (site := sharedSite (siteAt linked i)) entry.valid entry.alignment
    entry.loaded entry.compressed entry.fetchRam (site_geometry linked i) pc
  have same : (sharedEncoding (siteAt linked i).encoding).fetchResult = (siteAt linked i).encoding.fetchResult := by
    cases (siteAt linked i).encoding <;> rfl
  exact result.trans (congrArg (fun value => EStateM.Result.ok value s) same)

theorem BodyReplay.append {base stop : Address} {s t u : Machine} {head tail : List (Machine × Site)}
    (a : BodyReplay linked base stop s head t) (b : BodyReplay linked base stop t tail u) :
    BodyReplay linked base stop s (head ++ tail) u := by
  induction a with
  | done => exact b
  | next site member pc inside fetched decoded retired _ ih =>
    exact .next site member pc inside fetched decoded retired (ih b)

theorem retire_at {place : Placement} {s updated : Machine} {base stop : Address}
    (entry : Ready linked place s base stop) (i : SiteIndex)
    (pc : s.regs.get? .PC = some (sitePC linked base i))
    (effect : (executeScalar (siteAt linked i).scalar).run
      (put s .nextPC (sitePC linked base i + BitVec.ofNat 64 (siteAt linked i).encoding.width)) =
        .ok (.Retire_Success ()) updated)
    {resumeAt : Address} (nextPc : updated.regs.get? .nextPC = some resumeAt) :
    BodyReplay linked base stop s [(s,siteAt linked i)] (put updated .PC resumeAt) := by
  have member := site_mem linked i
  have native : (retireDecoded (siteAt linked i).encoding.width (siteAt linked i).instr).run s =
      .ok true (put updated .PC resumeAt) := by
    have get_pc : (get_arch_pc ()).run s = .ok (sitePC linked base i) s := run_read s .PC _ pc
    simp only [retireDecoded, run_bind, get_pc, run_next_pc, (decode_site linked s entry.compressed entry.landingPads member).2, effect,
      run_tick _ _ nextPc, run_pure]
  have away : sitePC linked base i ≠ stop := by
    intro eq
    apply entry.outside
    rw [← eq]
    apply offset_in_region entry.valid
    have bound := (site_geometry linked i).2.1
    change (siteAt linked i).offset + 2 ≤ 536 at bound
    change (siteAt linked i).offset < 536
    omega
  exact .next _ member pc away (fetch_loaded entry i pc)
    (decode_site linked s entry.compressed entry.landingPads member).1 native (.done _)

end Discv5.PacketEncode.RISCV64
