import Proofs.Discv5HandleMessageRISCV64Jumps
import Proofs.Discv5NodeAddRISCV64Store

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.Bucket.RISCV64 (OrdinaryWordWrite patchWord word_regs)
open Discv5.SetEndpoint.RISCV64 (decodeGPR decodeGPR_put_pc store_word_result assignGPR
  assignGPR_nextPC assignGPR_run)

open Discv5.NodeAdd.RISCV64 (Kept)
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

open Discv5.Bucket.RISCV64 (put_replace)

def decoderDelta : Binary → BitVec 21
  | .runner => 28464
  | .node => 29648

def DecoderLinked (p : Placement) (base : Address) (s : Machine) (parser : Address) :=
  ∃ b : Binary, ImageMapped (view p s) base (imageBytes b) ∧
    sitePC base 44 + (decoderDelta b).signExtend 64 = parser

theorem decoder_geometry (b : Binary) :
    ValidSite (imageBytes b) 316 (sharedSite (decoderSite b)) := by
  cases b <;> unfold ValidSite <;> simp only [sharedSite,decoderSite,sharedEncoding] <;> decide +kernel

theorem decode_decoder (m : Machine) (b : Binary)
    (pads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m) :
    (decoderSite b).encoding.decode.run m = .ok (decoderSite b).instr m := by
  have pause : (currentlyEnabled .Ext_Zihintpause).run m = .ok true m := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  have reg (w : BitVec 5) :
      (encdec_reg_backwards w).run m = .ok (.Regidx (Sail.BitVec.extractLsb w 4 0)) m := rfl
  cases b <;> simp only [decoderSite,Encoding.decode] <;> unfold encdec_backwards
  all_goals
    simp (config := {decide := true}) only [↓run_bind, ↓run_pure, pause,pads,reg, ↓reduceIte]
    try rfl

theorem decoder_jump {p : Placement} {s : Machine} {base stop parser : Address}
    (entry : Ready p s base stop)
    (pc : s.regs.get? .PC = some (sitePC base 44))
    (linked : DecoderLinked p base s parser)
    (aligned : Sail.BitVec.access parser 0 = 0#1)
    (zca : (currentlyEnabled .Ext_Zca).run (put s .nextPC (fallPC base 44)) =
      .ok true (put s .nextPC (fallPC base 44))) :
    BodyReplay base stop s [mark base 44] (called s parser (sitePC base 45)) := by
  obtain ⟨b,loaded,target⟩ := linked
  let imm := decoderDelta b
  have op : (decoderSite b).scalar = .JAL (imm,.Regidx 1) := by cases b <;> rfl
  let ready := put s .nextPC (fallPC base 44)
  have pc' : ready.regs.get? .PC = some (sitePC base 44) :=
    (read_put_other _ _ _ _ (by decide)).trans pc
  have ret : fallPC base 44 = sitePC base 45 := pc_add base 44 45 _ rfl
  have next : ready.regs.get? .nextPC = some (sitePC base 45) :=
    (read_put _ _ _).trans (congrArg some ret)
  have dest : sitePC base 44 + imm.signExtend 64 = parser := by
    exact target
  have grant := permit_jump ready (sitePC base 44 + imm.signExtend 64) (by rw [dest]; exact aligned) zca
  rw [dest] at grant
  have jump : (jump_to (sitePC base 44 + sign_extend (m := 64) imm)).run ready =
      .ok (.Retire_Success ()) (put s .nextPC (parser)) := by
    change (jump_to (sitePC base 44 + imm.signExtend 64)).run ready = _
    rw [dest,grant]
    exact congrArg (EStateM.Result.ok (ExecutionResult.Retire_Success ()))
      (put_replace s .nextPC (fallPC base 44) _)
  have write (t : Machine) : (wX_bits (.Regidx 1) (sitePC base 45)).run t =
      .ok () (put t .x1 (sitePC base 45)) := rfl
  have effect : (executeScalar (decoderSite b).scalar).run ready =
      .ok (.Retire_Success ()) (put (put s .nextPC (parser)) .x1 (sitePC base 45)) := by
    rw [op]
    change (execute_JAL imm (.Regidx 1)).run ready = _
    simp only [execute_JAL, get_next_pc, run_bind, run_pure, run_read ready .PC _ pc',
      run_read ready .nextPC _ next, jump, write]
  have plain : execute (decoderSite b).instr = executeScalar (decoderSite b).scalar := by
    cases b <;> rfl
  have width : (decoderSite b).encoding.width = 4 := by cases b <;> rfl
  have loc : base + BitVec.ofNat 64 (decoderSite b).offset = sitePC base 44 := by cases b <;> rfl
  have native : (retireDecoded (decoderSite b).encoding.width (decoderSite b).instr).run s =
      .ok true (called s parser (sitePC base 45)) := by
    have get_pc : (get_arch_pc ()).run s = .ok (sitePC base 44) s := run_read s .PC _ pc
    have nextPc : (put (put s .nextPC parser) .x1 (sitePC base 45)).regs.get? .nextPC = some parser :=
      (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
    change (executeScalar (decoderSite b).scalar).run (put s .nextPC (sitePC base 44 + BitVec.ofNat 64 4)) = _ at effect
    simp only [width,retireDecoded,run_bind,get_pc,run_next_pc,plain,effect,run_tick _ _ nextPc,run_pure]
    rfl
  have source : s.regs.get? .PC = some (base + BitVec.ofNat 64 (decoderSite b).offset) := by rwa [loc]
  have away : base + BitVec.ofNat 64 (decoderSite b).offset ≠ stop := by
    rw [loc]
    intro eq
    apply entry.outside
    rw [← eq]
    exact offset_in_region entry.valid (show 128 < 316 by decide)
  have fetch := fetch_site (site := sharedSite (decoderSite b)) entry.valid entry.alignment
    loaded entry.compressed entry.fetchRam (decoder_geometry b) source
  have same : (sharedEncoding (decoderSite b).encoding).fetchResult =
      (decoderSite b).encoding.fetchResult := by cases b <;> rfl
  have fetched := fetch.trans (congrArg (fun value => EStateM.Result.ok value s) same)
  have result := BodyReplay.next _ (.inr ⟨b,rfl⟩) source away fetched (decode_decoder s b entry.landingPads) native (.done _)
  cases b <;> exact result

end Discv5.HandleMessage.RISCV64
