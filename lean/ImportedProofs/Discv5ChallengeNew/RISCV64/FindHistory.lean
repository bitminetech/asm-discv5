import ImportedProofs.Discv5ChallengeNew.RISCV64.FindFetch
import ImportedProofs.Discv5ReseedRISCV64.CopySchedule

namespace Discv5.ChallengeNew.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline (Address)
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.RISCV64.LinuxRAM
open Discv5.NodeFind.RISCV64
open Discv5.Reseed.RISCV64 (Populated put_populated)
open Discv5.SetEndpoint.RISCV64 (decodeGPR assignGPR regNumber numberedReg
  assignGPR_run read_gpr_known load_byte_result load_word_result store_word_result)

set_option maxRecDepth 14000
set_option maxHeartbeats 3800000

open Discv5.Reseed.RISCV64 (UserDecodeProfile)
open Discv5.StoreBE.RISCV64 (patchRAM)
open Discv5.SetEndpoint.RISCV64 (decodeGPR_put_pc)
open Discv5.NodeAdd.RISCV64 (retireScalar successful_scalar_retirement)
open Discv5.Reseed.RISCV64 (PeerWrite TranslatedMemory applyPeer applyHistory applyHistory_regs)

variable {p : Placement} {initial s t : Machine} {width : Nat} {base pc : Address} {op : instruction}
  {layout : TranslatedMemory} {ordinary : Address → Prop}

structure FindContext (layout : TranslatedMemory) (ordinary : Address → Prop)
    (p : Placement) (initial : Machine) (base : Address) : Prop where
  entry : Discv5.NodeFind.RISCV64.Entry p initial base
  profile : UserDecodeProfile initial
  normal : ∀ w : PeerWrite layout ordinary, p.ordinary w.physical
  apart : ∀ w : PeerWrite layout ordinary, ¬ProtectedPhysical p initial base w.physical

theorem FindContext.patch (ctx : FindContext layout ordinary p initial base)
    (w : PeerWrite layout ordinary) :
    FindContext layout ordinary p (patchRAM initial w.physical w.byte) base := by
  have next := find_entry_patch ctx.entry (ctx.normal w) (ctx.apart w) w.byte
  have same := find_patch_state_pointer ctx.entry (ctx.apart w) w.byte
  refine ⟨next, find_profile ctx.entry ctx.profile
    (find_patch_stable (Frame.refl p initial).stable (ctx.normal w) w.byte), ctx.normal, ?_⟩
  rintro other ⟨a, inside, eq⟩
  apply ctx.apart other
  unfold Protected InputData DataBytes tableLoan table at inside
  rw [same] at inside
  exact ⟨a, inside, eq⟩

theorem FindGrantAt.patch (ctx : FindContext layout ordinary p initial base)
    (h : FindGrantAt p initial s pc op) (w : PeerWrite layout ordinary) :
    FindGrantAt p (patchRAM initial w.physical w.byte) (patchRAM s w.physical w.byte) pc op := by
  refine ⟨⟨h.word, ?_, h.store⟩, h.jump, h.branch⟩
  intro imm src dst eq
  obtain ⟨x, present, data⟩ := h.byte imm src dst eq
  refine ⟨x, present, ?_⟩
  unfold DataBytes tableLoan table
  rw [find_patch_state_pointer ctx.entry (ctx.apart w) w.byte]
  exact data

structure FindRetired (layout : TranslatedMemory) (ordinary : Address → Prop) (p : Placement)
    (initial s t : Machine) (base pc : Address) (width : Nat) (op : instruction) : Prop where
  context : FindContext layout ordinary p initial base
  state : FindState p initial s
  position : s.regs.get? .PC = some pc
  grant : FindGrantAt p initial s pc op
  supported : FindScalar op
  ran : (findRetire width op).run s = .ok true t

theorem FindRetired.patch (retire : FindRetired layout ordinary p initial s t base pc width op)
    (peer : Option (PeerWrite layout ordinary)) :
    FindRetired layout ordinary p (applyPeer initial peer) (applyPeer s peer) (applyPeer t peer)
      base pc width op := by
  cases peer with
  | none => exact retire
  | some w =>
    have ctx := retire.context
    have ran := retire.state.commutes ctx.entry ctx.profile retire.position retire.grant retire.supported
      retire.ran (ctx.normal w) (ctx.apart w) w.byte
    exact ⟨ctx.patch w, ⟨find_frame_patch_both retire.state.frame (ctx.normal w) w.byte, retire.state.live⟩,
      retire.position, retire.grant.patch ctx w, retire.supported, ran⟩

theorem FindRetired.history (retire : FindRetired layout ordinary p initial s t base pc width op)
    (past : List (Option (PeerWrite layout ordinary))) :
    FindRetired layout ordinary p (applyHistory past initial) (applyHistory past s) (applyHistory past t)
      base pc width op := by
  induction past with
  | nil => exact retire
  | cons peer _ ih => exact ih.patch peer

end Discv5.ChallengeNew.RISCV64
