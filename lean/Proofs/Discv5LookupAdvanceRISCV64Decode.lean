import Models.Discv5LookupAdvanceRISCV64
import Proofs.RISCV64LinuxRAM

namespace Discv5.LookupAdvance.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site Encoding encodingAt)
open Discv5.Bucket.RISCV64 (storeSite loadSite)
set_option maxRecDepth 60000
set_option maxHeartbeats 10000000

private def imageSite (site : Site) : Bool :=
  decide (site.offset % 2 = 0 ∧ site.offset + site.encoding.width ≤ Image.riscv64.length) &&
    decide (encodingAt linkedBytes site.offset = some site.encoding)

theorem image_site {site : Site} (member : site ∈ sites) :
    (site.offset % 2 = 0 ∧ site.offset + site.encoding.width ≤ Image.riscv64.length) ∧
      encodingAt linkedBytes site.offset = some site.encoding := by
  have image : sites.all imageSite = true := by decide +kernel
  simpa only [imageSite, Bool.and_eq_true, decide_eq_true_eq] using List.all_eq_true.mp image site member

private theorem decode_register (word : BitVec 5) (m : Machine) :
    (encdec_reg_backwards word).run m = .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) m := rfl

private theorem pause_enabled (m : Machine) : (currentlyEnabled .Ext_Zihintpause).run m = .ok true m := by
  simp only [currentlyEnabled, hartSupports, run_pure]

private theorem mul_operands0 (m : Machine) :
    (encdec_mul_op_backwards (Sail.BitVec.extractLsb (0x03198a33#32) 14 12)).run m =
      .ok lowProduct m := rfl

set_option maxHeartbeats 64000000 in
set_option linter.unusedSimpArgs false in
theorem decode_site (m : Machine) (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (mulExtension : (currentlyEnabled .Ext_M).run m = .ok true m)
    (zmmul : ∃ enabled, (currentlyEnabled .Ext_Zmmul).run m = .ok enabled m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) {site : Site} (member : site ∈ sites) :
    site.encoding.decode.run m = .ok site.instr m := by
  obtain ⟨mulAvailable, zmmul⟩ := zmmul
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [storeSite, loadSite, Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decode_register,
      compressed, landingPads, pause_enabled, mulExtension, zmmul, Bool.true_or, ↓reduceIte]
    try rfl
  · erw [mul_operands0]
    simp only [mulExtension, zmmul, Bool.true_or, ↓reduceIte, run_pure]
    rfl
  · erw [mul_operands0]
    simp only [mulExtension, zmmul, Bool.true_or, ↓reduceIte, run_pure]
    rfl

theorem scalar_of_site {site : Site} (member : site ∈ sites) :
    execute site.instr = executeScalar site.scalar := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rfl

inductive Child where
  | lookup_distances | request_start | emit_done
  deriving DecidableEq

def childOffset : Child → BitVec 64
  | .lookup_distances => 144
  | .request_start => 1040
  | .emit_done => 1328

def childAtOffset : Nat → Option Child
  | 152 => some .lookup_distances
  | 172 => some .request_start
  | 212 => some .emit_done
  | _ => none

def callSiteMatches (site : Site) : Bool :=
  match childAtOffset site.offset, site.scalar with
  | some child, .JAL (displacement, .Regidx dst) =>
    dst == 1 && BitVec.ofNat 64 site.offset + displacement.signExtend 64 == -childOffset child
  | none, .JAL (delta, .Regidx dst) =>
    dst == 0 && ((site.offset == 106 && delta.signExtend 64 == (-36 : BitVec 64)) ||
      (site.offset == 186 && delta.signExtend 64 == (4 : BitVec 64)) ||
      (site.offset == 192 && delta.signExtend 64 == (-80 : BitVec 64)))
  | none, .JALR (offset, .Regidx src, .Regidx dst) =>
    site.offset == 244 && offset == 0 && src == 1 && dst == 0
  | none, _ => true
  | some _, _ => false

theorem every_call_site_exact {site : Site} (h : site ∈ sites) : callSiteMatches site = true :=
  List.all_eq_true.mp (show sites.all callSiteMatches = true by decide +kernel) site h

theorem boundaries : (sites.map (fun site => site.encoding.width)).scanl Nat.add 0 =
    sites.map (·.offset) ++ [Image.riscv64.length] := by decide +kernel

end Discv5.LookupAdvance.RISCV64
