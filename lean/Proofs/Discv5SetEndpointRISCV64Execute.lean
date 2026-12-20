import Proofs.Discv5SetEndpointRISCV64Fetch
import Proofs.Discv5BucketRISCV64Execute

namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site link)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.RISCV64.LinkedFetch (offset_in_region)
set_option linter.unusedSimpArgs false

set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

theorem Kept.refl (s : Machine) : Kept s s := ⟨fun _ _ => rfl,rfl,rfl,rfl,rfl⟩
theorem Kept.trans {a b c : Machine} (ab : Kept a b) (bc : Kept b c) : Kept a c :=
  ⟨fun r unchanged => (bc.registers r unchanged).trans (ab.registers r unchanged),
    bc.tags.trans ab.tags,bc.effects.trans ab.effects,bc.cycles.trans ab.cycles,bc.choices.trans ab.choices⟩
theorem Frame.refl (p : Placement) (s : Machine) : Frame p s s :=
  ⟨⟨.refl s,.refl _ _⟩,fun _ _ => rfl,.refl s⟩

theorem Frame.put {p : Placement} {s t : Machine} (frame : Frame p s t)
    (r : Register) (value : RegisterType r) (canWrite : volatile r = true) :
    Frame p s (put t r value) := by
  refine ⟨⟨frame.stable.1.trans ⟨?_,rfl,rfl,rfl,rfl⟩,frame.stable.2⟩,frame.outside,frame.present.write r value⟩
  intro other unchanged
  apply read_put_other
  intro equal
  subst other
  simp [canWrite] at unchanged

theorem Replay.append {p : Placement} {base stop : Address} {s t u : Machine} {head tail : List Event}
    (a : Replay p base stop s head t) (b : Replay p base stop t tail u) :
    Replay p base stop s (head ++ tail) u := by
  induction a with
  | done => exact b
  | next site pc inside fetched decoded retired _ ih =>
    exact .next site pc inside fetched decoded retired (ih b)
  | entrySet offset linked pc inside call ready executed returned _ ih =>
    rw [List.append_assoc]
    exact .entrySet offset linked pc inside call ready executed returned (ih b)
  | storeBE pc inside call ready executed returned _ ih =>
    rw [List.append_assoc]
    exact .storeBE pc inside call ready executed returned (ih b)

def fallPC (base : Address) (i : SiteIndex) : Address :=
  sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width

def prepared (base : Address) (i : SiteIndex) (s : Machine) : Machine := put s .nextPC (fallPC base i)

def observation (s : Machine) (base : Address) (i : SiteIndex) : Access :=
  observe s (sitePC base i) (siteAt i)

theorem listed (i : SiteIndex) : siteAt i ∈ sites := List.getElem_mem i.isLt

theorem retire_at {place : Placement} {initial s updated : Machine} {base : Address} (i : SiteIndex)
    (entry : Entry place initial base) (frame : Frame place initial s)
    (pc : s.regs.get? .PC = some (sitePC base i))
    (effect : (executeScalar (siteAt i).scalar).run
      (put s .nextPC (sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width)) =
        .ok (.Retire_Success ()) updated)
    {resumeAt : Address} (nextPc : updated.regs.get? .nextPC = some resumeAt) :
    Replay place base (link initial) s [.caller (observe s (sitePC base i) (siteAt i))] (put updated .PC resumeAt) := by
  obtain ⟨comp,pads,mul,mmul⟩ := entry.platform.profile s frame.stable.1
  have fetched := actual_fetch entry frame i pc
  have decode := decoded s comp pads (listed i)
  have native : (retireDecoded (siteAt i).encoding.width (siteAt i).instr).run s =
      .ok true (put updated .PC resumeAt) := by
    have get_pc : (get_arch_pc ()).run s = .ok (sitePC base i) s := run_read s .PC _ pc
    simp only [retireDecoded,run_bind,get_pc,run_next_pc,scalar_of_site (listed i),effect,
      run_tick _ _ nextPc,run_pure]
  have away : sitePC base i ≠ link initial := by
    intro eq
    have span : (callerCode base).Contains (sitePC base i) := by
      apply offset_in_region (entry.textValid (callerCode base) (by simp [codeRegions]))
      have h := (geometry (listed i)).2
      have len : image.length = 204 := by decide +kernel
      have positive : 0 < (siteAt i).encoding.width := by
        cases (siteAt i).encoding <;> simp [Discv5.LogDistance.RISCV64.Encoding.width]
      simpa [callerCode, len] using (show (siteAt i).offset < 204 by omega)
    have inside : (callerCode base).Contains (sitePC base i) := span
    exact entry.linkOutside ⟨callerCode base,by simp [codeRegions],eq ▸ inside⟩
  exact .next i pc away fetched decode native (.done _)

end Discv5.SetEndpoint.RISCV64
