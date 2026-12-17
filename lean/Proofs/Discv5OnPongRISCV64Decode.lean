import Models.Discv5OnPongRISCV64
import Proofs.RISCV64LinuxRAM

namespace Discv5.OnPong.RISCV64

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

set_option maxHeartbeats 64000000 in
set_option linter.unusedSimpArgs false in
theorem decode_site (m : Machine) (compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) {site : Site} (member : site ∈ sites) :
    site.encoding.decode.run m = .ok site.instr m := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [storeSite, loadSite, Encoding.decode]
    first | unfold encdec_compressed_backwards | unfold encdec_backwards
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decode_register,
      compressed, landingPads, pause_enabled, Bool.true_or, ↓reduceIte]
    try rfl

theorem scalar_of_site {site : Site} (member : site ∈ sites) :
    execute site.instr = executeScalar site.scalar := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rfl

inductive Child where
  | msg_field | item_uint | load_be | request_match | action | copy | request_end | node_find | request_start
  deriving DecidableEq

def childOffset : Child → BitVec 64
  | .msg_field => 880
  | .item_uint => 816
  | .load_be => 11840
  | .request_match => 5376
  | .action => 6432
  | .copy => 12000
  | .request_end => 2144
  | .node_find => 5120
  | .request_start => 2384

def childAtOffset : Nat → Option Child
  | 42 => some .msg_field
  | 50 => some .item_uint
  | 66 => some .load_be
  | 80 => some .request_match
  | 92 => some .msg_field
  | 130 => some .msg_field
  | 138 => some .item_uint
  | 160 => some .action
  | 206 => some .copy
  | 222 => some .copy
  | 232 => some .request_end
  | 240 => some .node_find
  | 268 => some .request_start
  | _ => none

def callSiteMatches (site : Site) : Bool :=
  match childAtOffset site.offset, site.scalar with
  | some child, .JAL (displacement, .Regidx dst) =>
    dst == 1 && BitVec.ofNat 64 site.offset + displacement.signExtend 64 == -childOffset child
  | none, .JAL _ => false
  | none, .JALR (offset, .Regidx src, .Regidx dst) =>
    site.offset == 300 && offset == 0 && src == 1 && dst == 0
  | none, _ => true
  | some _, _ => false

theorem every_call_site_exact {site : Site} (h : site ∈ sites) : callSiteMatches site = true :=
  List.all_eq_true.mp (show sites.all callSiteMatches = true by decide +kernel) site h

theorem boundaries : (sites.map (fun site => site.encoding.width)).scanl Nat.add 0 =
    sites.map (·.offset) ++ [Image.riscv64.length] := by decide +kernel

end Discv5.OnPong.RISCV64
