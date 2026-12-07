import Models.Discv5RequestMessageRISCV64
import Proofs.RISCV64LinuxRAM

namespace Discv5.RequestMessage.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.LogDistance.RISCV64 (Machine Site Encoding encodingAt)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (storeSite loadSite)
open MsgFinish.RISCV64 (moveSite scalarSite)

theorem image_bytes : sites.flatMap (·.encoding.bytes) = image.map UInt8.toBitVec := by
  decide +kernel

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
    simp only [storeSite, loadSite, moveSite, scalarSite, Encoding.decode]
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

theorem store_call_target (base : BitVec 64) : base + 58#64 + (-9290#64) = storeTarget base := by
  rw [storeTarget, BitVec.add_assoc, BitVec.sub_eq_add_neg]
  rfl

theorem ping_call_target (base : BitVec 64) : base + 84#64 + (-9092#64) = uintTarget base := by
  rw [uintTarget, BitVec.add_assoc, BitVec.sub_eq_add_neg]
  rfl

theorem distance_call_target (base : BitVec 64) : base + 120#64 + (-9128#64) = uintTarget base := by
  rw [uintTarget, BitVec.add_assoc, BitVec.sub_eq_add_neg]
  rfl

theorem finish_call_target (base : BitVec 64) : base + 148#64 + (-1428#64) = finishTarget base := by
  rw [finishTarget, BitVec.add_assoc, BitVec.sub_eq_add_neg]
  rfl

end Discv5.RequestMessage.RISCV64
