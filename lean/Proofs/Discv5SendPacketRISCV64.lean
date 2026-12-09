import Models.Discv5SendPacketRISCV64
import Proofs.RISCV64LinuxRAM

namespace Discv5.SendPacket.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site Encoding encodingAt)

open Discv5.Action.RISCV64 (move scalar)

theorem exact_extent : image.length = 124 := by decide +kernel

theorem encoding_at {site : Site} (inside : site ∈ sites) :
    encodingAt (image.map UInt8.toBitVec) site.offset = some site.encoding := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at inside
  repeat' rcases inside with rfl | inside
  all_goals first | subst site | skip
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
  repeat' rcases inside with rfl | inside
  all_goals first | subst site | skip
  all_goals
    simp only [move, scalar, Discv5.Bucket.RISCV64.loadSite, Discv5.Bucket.RISCV64.storeSite, Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decode_register,
      compressed, landingPads, pause_enabled, ↓reduceIte]
    try rfl

theorem scalar_of_site {site : Site} (inside : site ∈ sites) :
    execute site.instr = executeScalar site.scalar := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at inside
  repeat' rcases inside with rfl | inside
  all_goals first | subst site | skip
  all_goals rfl

theorem action_target (base : Address) : base + 54#64 + (-182#64) = actionPC base := by
  rw [actionPC, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem endpoint_target (base : Address) : base + 72#64 + (-5768#64) = copyPC base := by
  rw [copyPC, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem copy_target (base : Address) : base + 90#64 + (-5786#64) = copyPC base := by
  rw [copyPC, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

end Discv5.SendPacket.RISCV64
