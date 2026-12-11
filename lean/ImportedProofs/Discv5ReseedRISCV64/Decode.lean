import ImportedProofs.Discv5ReseedRISCV64.Image
import Models.Discv5ShellSendRISCV64LinuxImage

namespace Discv5.Reseed.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.ShellSend.RISCV64.Linux (expand)
open Discv5.LoadBE.RISCV64 (Encoding Site Machine encodingAt decodeAt)

def imageBytes (which : LinkedImage) : List (BitVec 8) := (image which).map UInt8.toBitVec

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

private theorem pause_enabled (m : Machine) :
    (currentlyEnabled .Ext_Zihintpause).run m = .ok true m := by
  simp only [currentlyEnabled, hartSupports, run_pure]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 60000000 in
set_option linter.unusedSimpArgs false in
theorem decoded_with_extensions (m : Machine)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) {which : LinkedImage} {site : Site}
    (member : site ∈ sites which) : site.encoding.decode.run m = .ok site.instr m := by
  cases which <;>
    simp only [sites, prefixSites, resumeSites, restoreSites, runnerCopy, runnerSha, nodeCopy, nodeSha,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at member
  repeat' rcases member with rfl | member
  all_goals first | subst site | skip
  all_goals
    simp only [Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, run_decode_register,
      compressed, landingPads, pause_enabled, ↓reduceIte]
    try rfl

private theorem encoding_at {which : LinkedImage} {site : Site} (member : site ∈ sites which) :
    encodingAt (imageBytes which) site.offset = some site.encoding := by
  cases which <;>
    simp only [sites, prefixSites, resumeSites, restoreSites, runnerCopy, runnerSha, nodeCopy, nodeSha,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at member
  repeat' rcases member with rfl | member
  all_goals first | subst site | skip
  all_goals decide +kernel

/-- The pinned Sail decoder interprets the linked RV64GC code under its
explicit extension configuration, preserving the machine state. -/
theorem decode_linked (which : LinkedImage) (bytes : List (BitVec 8)) (m : Machine) (image : bytes = imageBytes which)
    (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m)
    {site : Site} (member : site ∈ sites which) :
    decodeAt bytes site.offset m = some (site.encoding.width, .ok site.instr m) := by
  unfold decodeAt
  rw [image, encoding_at member]
  simp [decoded_with_extensions m compressed landingPads member]

theorem scalar_at {which : LinkedImage} {site : Site} (member : site ∈ sites which) :
    match site.encoding with
    | .base _ => site.instr = site.scalar
    | .compressed _ => expand site.instr = some (.ExecuteAs site.scalar) := by
  cases which <;>
    simp only [sites, prefixSites, resumeSites, restoreSites, runnerCopy, runnerSha, nodeCopy, nodeSha,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at member
  repeat' rcases member with rfl | member
  all_goals first | subst site | skip
  all_goals rfl

end Discv5.Reseed.RISCV64
