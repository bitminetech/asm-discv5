import ImportedProofs.Discv5ENRDecode.RISCV64.Decodes

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.LogDistance.RISCV64 (Machine Site Encoding)
open Discv5.RISCV64.LinuxRAM (run_pure run_bind run_map)

private theorem decode_register (word : BitVec 5) (m : Machine) :
    (encdec_reg_backwards word).run m = .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) m := rfl

private theorem pause_enabled (m : Machine) : (currentlyEnabled .Ext_Zihintpause).run m = .ok true m := by
  simp only [currentlyEnabled, hartSupports, run_pure]

local macro "decodeSites" : tactic =>
  `(tactic| (
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decode_register,
      ‹(currentlyEnabled .Ext_Zca).run _ = _›, ‹(currentlyEnabled .Ext_Zicfilp).run _ = _›,
      pause_enabled, encdec_bop_backwards, encdec_uop_backwards, ↓reduceIte]
    try rfl))

set_option maxRecDepth 1000000
set_option maxHeartbeats 60000000
set_option linter.unusedSimpArgs false


theorem decode_part8 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    Decodes m sites8 := by
  intro site inside
  simp only [sites8, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [Encoding.decode] <;> decodeSites

theorem decode_part9 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    Decodes m sites9 := by
  intro site inside
  simp only [sites9, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [Encoding.decode] <;> decodeSites

theorem decode_part10 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    Decodes m sites10 := by
  intro site inside
  simp only [sites10, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [Encoding.decode] <;> decodeSites

theorem decode_part11 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    Decodes m sites11 := by
  intro site inside
  simp only [sites11, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [Encoding.decode] <;> decodeSites

end Discv5.ENRDecode.RISCV64
