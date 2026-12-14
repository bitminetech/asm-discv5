import ImportedProofs.Discv5ChallengeNew.RISCV64.RandomStack

namespace Discv5.ChallengeNew.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Reseed.RISCV64 (VirtualState sameExec PeerWrite NativeEffects frame_widen)
open Discv5.MessageDecrypt.RISCV64 (childView child_executable restoreRights)

theorem random_address (linked : LinkedImage) :
    randomBase (wrappedAddress linked) = Discv5.Random.RISCV64.wrappedAddress linked := by
  cases linked <;> decide +kernel

theorem random_stage_grant {layout ordinary p linked initial machine current native}
    {callee : Discv5.Copy.RISCV64.Placement}
    (entry : Entry layout ordinary p linked initial machine)
    (resources : StageResources linked initial current)
    (view : VirtualState layout native current)
    (system : SystemRegistersAgree machine native) (frameState : RAMFrame ordinary machine native)
    (sp : current.reg 2 = frame initial) (root : current.reg 10 = cpuRoot initial)
    {offset : Nat} (fit : offset + 16 ≤ 136)
    (pointer : current.reg 11 = initial.reg 11 + BitVec.ofNat 64 offset)
    (count : current.reg 12 = 16#64)
    (pc : current.pc = randomBase (wrappedAddress linked))
    (resumeEven : (current.reg 1).toNat % 2 = 0)
    (loaded : Discv5.Random.RISCV64.WrapperLoaded linked (randomBase (wrappedAddress linked)) initial.mem)
    (exec : initial.mem.canExec (randomBase (wrappedAddress linked)) 156 = true)
    (deployment :
      let child := childView (randomScope linked initial current) current
      Discv5.Random.RISCV64.DeploymentGrant
        (restrictOwnership layout (Discv5.Random.RISCV64.callerBacking layout linked child))
        ordinary callee linked (Discv5.Random.RISCV64.entered linked child) native) :
    RandomGrant layout ordinary callee linked (childView (randomScope linked initial current) current) native := by
  let child := childView (randomScope linked initial current) current
  have platform := peer_platform_rebase entry.authority system resources.permits frameState
  have ⟨saved, restore⟩ := random_child_stack_permits entry resources sp
  have text (i : Nat) (valid : i < 156) : InLoans (readLoans linked initial)
      (randomBase (wrappedAddress linked) + BitVec.ofNat 64 i) :=
    loanAt (r := ⟨randomBase (wrappedAddress linked), 156⟩)
      (by simp [readLoans, codeLoans]) (by
        change (randomBase (wrappedAddress linked)).toNat + 156 ≤ 2^64
        rw [random_address]
        exact Discv5.Random.RISCV64.wrapped_fits linked) valid
  have knows : Discv5.Random.RISCV64.WrapperLoaded linked
      (Discv5.Random.RISCV64.wrappedAddress linked) child.mem := by
    rw [← random_address]
    intro i fit
    exact (resources.readOnly _ (text i (by rw [Discv5.Random.RISCV64.image_length] at fit; omega))).trans
      (loaded i fit)
  have canExec : child.mem.canExec (Discv5.Random.RISCV64.wrappedAddress linked) 156 = true := by
    rw [← random_address]
    exact child_executable ((sameExec resources.permits _ _).trans exec) (fun i fit => Or.inl (text i fit))
  have currentPC : child.pc = Discv5.Random.RISCV64.wrappedAddress linked := pc.trans (random_address linked)
  exact random_grant_from_caller entry
    ⟨random_child_view view, random_child_platform platform, currentPC, knows, canExec, saved, restore, resumeEven,
      random_regions (current := child) entry sp root fit pointer count, deployment⟩
    sp root fit pointer count

theorem random_stage_scheduled {layout ordinary p linked initial machine current native}
    {callee : Discv5.Copy.RISCV64.Placement}
    (entry : Entry layout ordinary p linked initial machine)
    (resources : StageResources linked initial current)
    (grant : RandomGrant layout ordinary callee linked
      (childView (randomScope linked initial current) current) native)
    (sp : current.reg 2 = frame initial) (root : current.reg 10 = cpuRoot initial)
    {offset : Nat} (fit : offset + 16 ≤ 136)
    (pointer : current.reg 11 = initial.reg 11 + BitVec.ofNat 64 offset)
    (count : current.reg 12 = 16#64)
    (peers : List (Option (PeerWrite layout ordinary)))
    (slots : peers.length = Discv5.Random.RISCV64.ticks linked (childView (randomScope linked initial current) current)) :
    let child := childView (randomScope linked initial current) current
    let owned := Discv5.Random.RISCV64.callerBacking layout linked child
    let childLayout := restrictOwnership layout owned
    let childPeers := peers.map (Option.map (restrictPeer (owns := owned)))
    ∃ final events completed,
      Discv5.Random.RISCV64.ExactRun childLayout ordinary callee linked child native childPeers events final ∧
      Discv5.Random.RISCV64.WrapperEffect linked child completed ∧
      VirtualState layout final (restoreRights current completed) ∧
      StageResources linked initial (restoreRights current completed) ∧
      RAMFrame ordinary native final ∧ SystemRegistersAgree native final ∧ NativeEffects native final ∧
      Discv5.Random.RISCV64.ScheduledSegment childLayout ordinary linked native childPeers final := by
  dsimp only
  let child := childView (randomScope linked initial current) current
  have writes := random_writes_covered (linked := linked) entry.stackDepth
    (show child.reg 2 = frame initial from sp) (show child.reg 10 = cpuRoot initial from root)
    (random_chunk_is_slot (linked := linked) entry.slotFits fit
      (show child.reg 11 = _ from pointer) (show child.reg 12 = _ from count))
  obtain ⟨final, events, completed, ran, view, effect, _, _, frame, system, effects, segment⟩ :=
    random_scheduled grant peers slots
  refine ⟨final, events, completed, ran, effect, child_restores_parent_view view,
    random_preserves_read_loans entry resources _ writes effect, frame_widen frame ?_, system, effects, segment⟩
  intro a modified
  rcases modified with owned | ⟨peer, _, same⟩
  · obtain ⟨virtual, cell, backing⟩ := owned
    exact backing ▸ entry.authority.ownsOrdinary _ (entry.owned _ (writes _ cell))
  · exact same ▸ peer.writable

end Discv5.ChallengeNew.RISCV64
