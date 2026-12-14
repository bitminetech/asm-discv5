import ImportedProofs.Discv5PacketDecode.RISCV64.Sites
import Proofs.RISCV64LinuxRAM

namespace Discv5.PacketDecode.RISCV64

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

def Decodes (m : Machine) (sites : List Site) : Prop :=
  ∀ site ∈ sites, site.encoding.decode.run m = .ok site.instr m

set_option maxRecDepth 1000000
set_option maxHeartbeats 60000000
set_option linter.unusedSimpArgs false

theorem decode_prologue (m : Machine) (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) : Decodes m sites0 := by
  intro site inside
  simp only [sites0, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [Encoding.decode] <;> decodeSites

private theorem decode_part1 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    Decodes m sites1 := by
  intro site inside
  simp only [sites1, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [Encoding.decode] <;> decodeSites

private theorem decode_part2 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) (linked : LinkedImage) :
    Decodes m (sites2 linked) := by
  intro site inside
  cases linked <;>
  simp only [sites2, List.mem_cons, List.not_mem_nil, or_false] at inside
  all_goals
    rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Encoding.decode, ctrEdge, ctrWord] <;> decodeSites

private theorem decode_part3 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    Decodes m sites3 := by
  intro site inside
  simp only [sites3, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [Encoding.decode] <;> decodeSites

private theorem decode_part4 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    Decodes m sites4 := by
  intro site inside
  simp only [sites4, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [Encoding.decode] <;> decodeSites

private theorem decode_part5 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    Decodes m sites5 := by
  intro site inside
  simp only [sites5, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [Encoding.decode] <;> decodeSites

private theorem decode_part6 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    Decodes m sites6 := by
  intro site inside
  simp only [sites6, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [Encoding.decode] <;> decodeSites

private theorem decode_part7 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    Decodes m sites7 := by
  intro site inside
  simp only [sites7, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [Encoding.decode] <;> decodeSites

private theorem decode_part8 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    Decodes m sites8 := by
  intro site inside
  simp only [sites8, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [Encoding.decode] <;> decodeSites

theorem decoded (m : Machine) (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m)
    {linked : LinkedImage} {site : Site} (inside : site ∈ sites linked) :
    site.encoding.decode.run m = .ok site.instr m := by
  simp only [sites, List.mem_append, or_assoc] at inside
  rcases inside with h | h | h | h | h | h | h | h | h
  · exact decode_prologue m compressed landingPads site h
  · exact decode_part1 m compressed landingPads site h
  · exact decode_part2 m compressed landingPads linked site h
  · exact decode_part3 m compressed landingPads site h
  · exact decode_part4 m compressed landingPads site h
  · exact decode_part5 m compressed landingPads site h
  · exact decode_part6 m compressed landingPads site h
  · exact decode_part7 m compressed landingPads site h
  · exact decode_part8 m compressed landingPads site h

end Discv5.PacketDecode.RISCV64
