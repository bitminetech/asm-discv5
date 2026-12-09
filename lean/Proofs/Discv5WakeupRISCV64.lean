import Models.Discv5WakeupRISCV64
import Proofs.RISCV64LinuxRAM

namespace Discv5.Wakeup.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site Encoding encodingAt)

theorem exact_extent : image.length = 142 := by decide +kernel

theorem encoding_at {site : Site} (inside : site ∈ sites) :
    encodingAt (image.map UInt8.toBitVec) site.offset = some site.encoding := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

private theorem decode_register (word : BitVec 5) (m : Machine) :
    (encdec_reg_backwards word).run m = .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) m := rfl

private theorem pause_enabled (m : Machine) : (currentlyEnabled .Ext_Zihintpause).run m = .ok true m := by
  simp only [currentlyEnabled, hartSupports, run_pure]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
set_option linter.unusedSimpArgs false in
theorem decoded (m : Machine) (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) {site : Site} (inside : site ∈ sites) :
    site.encoding.decode.run m = .ok site.instr m := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [Discv5.Action.RISCV64.move, scalar, Discv5.Bucket.RISCV64.loadSite,
      Discv5.Bucket.RISCV64.storeSite, Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decode_register,
      compressed, landingPads, pause_enabled, ↓reduceIte]
    try rfl

theorem scalar_of_site {site : Site} (inside : site ∈ sites) : execute site.instr = executeScalar site.scalar := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rfl

theorem target_at_call (base : Address) : base + 102#64 + (-10742#64) = target base := by
  rw [target, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem resume_at_call (base : Address) : base + 102#64 + 4#64 = resume base := by
  rw [resume, BitVec.add_assoc]
  rfl

/-- The five data instructions used by both deadline selections implement a
minimum without altering the instruction trace based on the result. -/
theorem mask_min (current candidate : Address) :
    current ^^^ ((candidate ^^^ current) &&&
      (0 - (if candidate < current then 1 else 0))) =
      (if candidate < current then candidate else current) := by
  by_cases less : candidate < current
  · simp only [if_pos less, show (0 : Address) - 1 = BitVec.allOnes 64 from rfl, BitVec.and_allOnes]
    rw [BitVec.xor_comm candidate current, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  · simp [less]

end Discv5.Wakeup.RISCV64
