import Models.Discv5PacketEncodeRISCV64
import Proofs.RISCV64LinuxRAM

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site Encoding encodingAt)
set_option maxRecDepth 30000
set_option maxHeartbeats 14000000

theorem image_extent (linked : LinkedImage) : (image linked).length = extent := by
  cases linked <;> decide +kernel

theorem instruction_encodings (linked : LinkedImage) :
    starts.map (encodingAt (image linked)) = (encodings linked).map some := by
  cases linked <;> decide +kernel

theorem sites_match_image (linked : LinkedImage) :
    ((sites linked).map (·.offset), (sites linked).map (·.encoding)) = (starts, encodings linked) := by
  cases linked <;> decide +kernel

private def checkTransfer (linked : LinkedImage) (s : Site) : Bool :=
  match s.scalar with
  | .JAL (d, .Regidx rd) =>
    if rd == 1 then
      s.offset ∈ callSites && linkedAddress linked + BitVec.ofNat 64 s.offset + d.signExtend 64 ==
        callDestination linked s.offset
    else rd == 0 && !(callSites.contains s.offset)
  | .JALR (d, .Regidx rs, .Regidx rd) =>
    s.offset == 532 && d == 0 && rs == 1 && rd == 0 && !(callSites.contains s.offset)
  | _ => !(callSites.contains s.offset)

theorem linked_calls (linked : LinkedImage) :
    ((sites linked).map (·.offset)).filter (callSites.contains ·) = callSites ∧
      (sites linked).all (checkTransfer linked) = true := by
  cases linked <;> decide +kernel

private theorem decode_register (word : BitVec 5) (m : Machine) :
    (encdec_reg_backwards word).run m = .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) m := rfl

private theorem pause_enabled (m : Machine) : (currentlyEnabled .Ext_Zihintpause).run m = .ok true m := by
  simp only [currentlyEnabled, hartSupports, run_pure]

private def Correct (m : Machine) (s : Site) : Prop :=
  s.encoding.decode.run m = .ok s.instr m ∧
    execute s.instr = Discv5.NodeFind.RISCV64.executeScalar s.scalar

set_option linter.unusedSimpArgs false in
private theorem decode0 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m)
    {site : Site} (member : site ∈ sites0) : Correct m site := by
  simp only [sites0, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    refine ⟨?_, rfl⟩
    simp only [Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decode_register,
      compressed, landingPads, pause_enabled, Bool.true_or, ↓reduceIte]
    try rfl

set_option linter.unusedSimpArgs false in
private theorem decode1 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m)
    {site : Site} (member : site ∈ sites1) : Correct m site := by
  simp only [sites1, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    refine ⟨?_, rfl⟩
    simp only [Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decode_register,
      compressed, landingPads, pause_enabled, Bool.true_or, ↓reduceIte]
    try rfl

set_option linter.unusedSimpArgs false in
private theorem decode2 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m)
    {site : Site} (member : site ∈ sites2) : Correct m site := by
  simp only [sites2, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    refine ⟨?_, rfl⟩
    simp only [Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decode_register,
      compressed, landingPads, pause_enabled, Bool.true_or, ↓reduceIte]
    try rfl

set_option linter.unusedSimpArgs false in
private theorem decode3 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m)
    {site : Site} (member : site ∈ sites3) : Correct m site := by
  simp only [sites3, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    refine ⟨?_, rfl⟩
    simp only [Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decode_register,
      compressed, landingPads, pause_enabled, Bool.true_or, ↓reduceIte]
    try rfl

set_option linter.unusedSimpArgs false in
private theorem decode4 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m)
    {site : Site} (member : site ∈ sites4) : Correct m site := by
  simp only [sites4, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    refine ⟨?_, rfl⟩
    simp only [Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decode_register,
      compressed, landingPads, pause_enabled, Bool.true_or, ↓reduceIte]
    try rfl

set_option linter.unusedSimpArgs false in
private theorem decode5 (linked : LinkedImage) (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m)
    {site : Site} (member : site ∈ sites5 linked) : Correct m site := by
  simp only [sites5, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (first | unfold edge388 | unfold edge470) <;> cases linked
  all_goals
    refine ⟨?_, rfl⟩
    simp only [Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decode_register,
      compressed, landingPads, pause_enabled, Bool.true_or, ↓reduceIte]
    try rfl

set_option linter.unusedSimpArgs false in
private theorem decode6 (linked : LinkedImage) (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m)
    {site : Site} (member : site ∈ sites6 linked) : Correct m site := by
  simp only [sites6, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try (first | unfold edge388 | unfold edge470) <;> cases linked
  all_goals
    refine ⟨?_, rfl⟩
    simp only [Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decode_register,
      compressed, landingPads, pause_enabled, Bool.true_or, ↓reduceIte]
    try rfl

set_option linter.unusedSimpArgs false in
private theorem decode7 (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m)
    {site : Site} (member : site ∈ sites7) : Correct m site := by
  simp only [sites7, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    refine ⟨?_, rfl⟩
    simp only [Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decode_register,
      compressed, landingPads, pause_enabled, Bool.true_or, ↓reduceIte]
    try rfl

theorem decode_site (linked : LinkedImage) (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m)
    {site : Site} (member : site ∈ sites linked) :
    site.encoding.decode.run m = .ok site.instr m ∧
      execute site.instr = Discv5.NodeFind.RISCV64.executeScalar site.scalar := by
  simp only [sites, List.mem_append, or_assoc] at member
  rcases member with h | h | h | h | h | h | h | h
  · exact decode0 m compressed landingPads h
  · exact decode1 m compressed landingPads h
  · exact decode2 m compressed landingPads h
  · exact decode3 m compressed landingPads h
  · exact decode4 m compressed landingPads h
  · exact decode5 linked m compressed landingPads h
  · exact decode6 linked m compressed landingPads h
  · exact decode7 m compressed landingPads h

end Discv5.PacketEncode.RISCV64
