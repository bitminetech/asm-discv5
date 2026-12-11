import Models.Discv5ShellReceiveRISCV64LinuxImage
import Proofs.RISCV64LinkedFetch

namespace Discv5.ShellReceive.RISCV64.Linux

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.LoadBE.RISCV64 (Encoding Site Machine encodingAt decodeAt)

theorem image_bytes : sites.flatMap (·.encoding.bytes) = imageBytes := by
  decide +kernel

private theorem run_bind {α β : Type} (a : SailM α) (k : α → SailM β) (m : Machine) :
    ((a >>= k : SailM β).run m) = match a.run m with
    | .ok v m' => (k v).run m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Bind.bind, EStateM.bind]
  cases a m <;> rfl

private theorem run_map {α β : Type} (f : α → β) (a : SailM α) (m : Machine) :
    ((f <$> a : SailM β).run m) = match a.run m with
    | .ok v m' => .ok (f v) m'
    | .error e m' => .error e m' := by
  simp only [EStateM.run, Functor.map, EStateM.map]
  cases a m <;> rfl

private theorem run_pure {α : Type} (a : α) (m : Machine) :
    (pure a : SailM α).run m = .ok a m := rfl

private theorem run_decode_register (word : BitVec 5) (m : Machine) :
    (encdec_reg_backwards word).run m =
      .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) m := rfl

private theorem mul_decode (m : Machine) :
    (encdec_mul_op_backwards (Sail.BitVec.extractLsb 0x027e8eb3#32 14 12)).run m =
      .ok Discv5.ShellNow.LinuxRISCV64.lowProduct m := rfl

private theorem pause_enabled (m : Machine) :
    (currentlyEnabled .Ext_Zihintpause).run m = .ok true m := by
  simp only [currentlyEnabled, hartSupports, run_pure]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
set_option linter.unusedSimpArgs false in
theorem decoded_with_extensions (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m)
    (integerM : (currentlyEnabled .Ext_M).run m = .ok true m)
    {multiplyOnly : Bool} (optionalM : (currentlyEnabled .Ext_Zmmul).run m = .ok multiplyOnly m)
    {site : Site}
    (member : site ∈ sites) : site.encoding.decode.run m = .ok site.instr m := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
  repeat' rcases member with rfl | member
  all_goals first | subst site | skip
  all_goals
    simp only [Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
      compressed, landingPads, integerM, optionalM, mul_decode,
      Bool.true_or, pause_enabled, ↓reduceIte]
    try rfl
  erw [mul_decode]
  simp only [integerM, optionalM, Bool.true_or, ↓reduceIte, run_pure]
  rfl

private theorem encoding_at {site : Site} (member : site ∈ sites) :
    encodingAt imageBytes site.offset = some site.encoding := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
  repeat' rcases member with rfl | member
  all_goals first | subst site | skip
  all_goals decide +kernel

/-- The pinned Sail decoder interprets the linked RV64GC code under its
explicit extension configuration, preserving the machine state. -/
theorem decode_linked (bytes : List (BitVec 8)) (m : Machine) (image : bytes = imageBytes)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m)
    (integerM : (currentlyEnabled .Ext_M).run m = .ok true m)
    {multiplyOnly : Bool} (optionalM : (currentlyEnabled .Ext_Zmmul).run m = .ok multiplyOnly m)
    {site : Site} (member : site ∈ sites) :
    decodeAt bytes site.offset m = some (site.encoding.width, .ok site.instr m) := by
  unfold decodeAt
  rw [image, encoding_at member]
  simp [decoded_with_extensions m compressed landingPads integerM optionalM member]

theorem scalar_at {site : Site} (member : site ∈ sites) :
    match site.encoding with
    | .base _ => site.instr = site.scalar
    | .compressed _ => expand site.instr = some (.ExecuteAs site.scalar) := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
  repeat' rcases member with rfl | member
  all_goals first | subst site | skip
  all_goals rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem siteGeometry {site : Site} (listed : site ∈ sites) :
    Discv5.RISCV64.LinkedFetch.ValidSite imageBytes executableExtent site := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at listed
  repeat' rcases listed with rfl | listed
  all_goals first | subst site | skip
  all_goals unfold Discv5.RISCV64.LinkedFetch.ValidSite
  all_goals decide +kernel

end Discv5.ShellReceive.RISCV64.Linux
