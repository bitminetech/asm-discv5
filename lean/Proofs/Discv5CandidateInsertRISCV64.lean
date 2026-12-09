import Models.Discv5CandidateInsertRISCV64
import Proofs.RISCV64LinuxRAM

namespace Discv5.CandidateInsert.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.LogDistance.RISCV64 (Machine Site Encoding encodingAt)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (storeSite loadSite)
open Discv5.CandidateFind.RISCV64 (lowProduct executeScalar)

theorem image_bytes : sites.flatMap (·.encoding.bytes) = image.map UInt8.toBitVec := by
  decide +kernel

theorem encoding_at {site : Site} (inside : site ∈ sites) :
    encodingAt (image.map UInt8.toBitVec) site.offset = some site.encoding := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem decode_register (word : BitVec 5) (m : Machine) :
    (encdec_reg_backwards word).run m = .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) m := rfl

private theorem pause_enabled (m : Machine) : (currentlyEnabled .Ext_Zihintpause).run m = .ok true m := by
  simp only [currentlyEnabled, hartSupports, run_pure]

private theorem mul_operands (m : Machine) :
    (encdec_mul_op_backwards 0#3).run m = .ok lowProduct m := rfl

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
set_option linter.unusedSimpArgs false in
theorem decoded (m : Machine) (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (mulExtension : (currentlyEnabled .Ext_M).run m = .ok true m)
    (zmmul : ∃ enabled, (currentlyEnabled .Ext_Zmmul).run m = .ok enabled m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) {site : Site} (inside : site ∈ sites) :
    site.encoding.decode.run m = .ok site.instr m := by
  obtain ⟨mulAvailable, zmmul⟩ := zmmul
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [storeSite, loadSite, Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decode_register,
      compressed, landingPads, pause_enabled, mulExtension, zmmul, mul_operands, Bool.true_or, ↓reduceIte]
    try rfl
  all_goals
    erw [mul_operands]
    simp only [mulExtension, zmmul, Bool.true_or, ↓reduceIte, run_pure]
    rfl

theorem scalar_of_site {site : Site} (inside : site ∈ sites) :
    execute site.instr = executeScalar site.scalar := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem listed (i : SiteIndex) : siteAt i ∈ sites := List.getElem_mem i.isLt

theorem site_fits (i : SiteIndex) :
    (siteAt i).offset % 2 = 0 ∧
    (siteAt i).offset + (siteAt i).encoding.width ≤ image.length ∧
    ((siteAt i).offset % 4 = 0 ∨ (siteAt i).encoding.width = 4 →
      (siteAt i).offset + 4 ≤ executableExtent) :=
  (by decide +kernel : ∀ i : SiteIndex,
    (siteAt i).offset % 2 = 0 ∧
      (siteAt i).offset + (siteAt i).encoding.width ≤ image.length ∧
      ((siteAt i).offset % 4 = 0 ∨ (siteAt i).encoding.width = 4 →
        (siteAt i).offset + 4 ≤ executableExtent)) i

def directCall (offset : Nat) (callee : Callee) : Bool :=
  sites.any fun site =>
    site.offset == offset && match site.scalar with
      | .JAL (immediate, .Regidx 1) =>
        BitVec.ofNat 64 offset + immediate.signExtend 64 == callee.targetDelta
      | _ => false

theorem linked_calls : ∀ call ∈ calls, directCall call.1 call.2 = true :=
  List.all_eq_true.mp (by decide +kernel)

end Discv5.CandidateInsert.RISCV64
