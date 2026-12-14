import ImportedProofs.Discv5SendWhoareyouRISCV64.SendPeerBody

namespace Discv5.SendWhoareyou.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline (Address)
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.RISCV64.LinuxRAM
open Discv5.SendPacket.RISCV64
open Discv5.Reseed.RISCV64 (Populated put_populated)
open Discv5.SetEndpoint.RISCV64 (decodeGPR assignGPR regNumber numberedReg
  assignGPR_run read_gpr_known load_word_result store_word_result)

set_option maxRecDepth 14000
set_option maxHeartbeats 3800000

open Discv5.Reseed.RISCV64 (PeerWrite TranslatedMemory applyHistory applyHistory_regs
  CopyPeerAuthority copyPlan_history ScheduledCopyPath scheduledCopy actualCopyTrace
  actual_copy_plan copy_loop_populated)
open Discv5.Baseline (Region)

/-- Both nested Copy calls borrow only the regions protected by SendPacket. -/
theorem QueuePeerLoan.copy {p : Placement} {initial m : Machine} {actual : Nat}
    {base resume : Address} {source output : Region}
    {layout : TranslatedMemory} {ordinary : Address → Prop}
    (parent : QueuePeerLoan p initial base layout ordinary)
    (entry : Entry p actual initial base) (fits : Fits p initial)
    (ready : CopyReady p initial m base source output resume)
    (loans : CopyLoans p initial base source output resume)
    (peer : PeerWrite layout ordinary) :
    CopyPeerAuthority (copyPlacement p) (copyPC base) m peer := by
  obtain ⟨dst, src, _⟩ := copy_region_arguments ready loans
  refine ⟨parent.normal peer, fun a text => parent.outside peer a (.inl (.inr (.inr text))), ?_, ?_⟩
  · rw [src]
    exact fun a hit => parent.outside peer a (.inr (.inl (loans.sourceRead a hit)))
  · rintro ⟨i, fit, same⟩
    have ptr : Discv5.Copy.RISCV64.pointer m = output.base := congrArg Region.base dst
    rw [dst] at fit
    rw [ptr] at same
    have writable := action_in_buffer entry fits (.inl (loans.destinationWrite _ (region_byte loans.destinationValid fit)))
    exact parent.outside peer _ (.inr (.inr (.inr writable))) (BitVec.eq_of_toNat_eq same.symm)

theorem queue_history_append {layout : TranslatedMemory} {ordinary : Address → Prop}
    (current past : List (Option (PeerWrite layout ordinary))) (m : Machine) :
    applyHistory current (applyHistory past m) = applyHistory (current ++ past) m := by
  induction current with
  | nil => rfl
  | cons peer prior ih => simp only [List.cons_append, applyHistory, ih]

open Discv5.Copy.RISCV64 (Call pointer sourcePointer output link loopPlan publicTrace) in
theorem schedule_copy_after_history {p : Discv5.Copy.RISCV64.Placement}
    {base : Address} {m t : Machine} {events : List Discv5.Copy.RISCV64.Access}
    {layout : TranslatedMemory} {ordinary : Address → Prop}
    (entry : Discv5.Copy.RISCV64.Entry p base m) (call : Call base m t events)
    (permits : ∀ peer : PeerWrite layout ordinary, CopyPeerAuthority p base m peer)
    (peers past : List (Option (PeerWrite layout ordinary))) (ticks : peers.length = events.length) :
    ScheduledCopyPath layout ordinary base (applyHistory past m) peers events
      (applyHistory (peers.reverse ++ past) t) := by
  obtain ⟨shift, plan⟩ := copyPlan_history entry permits past
  have proof : CheckedCopy := RISCV64.discv5_copy.equal
  obtain ⟨⟨out, seen, shifted, _⟩, _⟩ := proof.termination p base _ shift
  have final : out = applyHistory past t := by
    rw [actual_copy_plan shift shifted, actual_copy_plan entry call]
    exact congrArg Prod.snd plan
  have trace : seen = events := by
    rw [actualCopyTrace shift shifted, actualCopyTrace entry call]
    unfold output pointer sourcePointer Discv5.Copy.RISCV64.count
    rw [applyHistory_regs]
  subst seen out
  rw [← queue_history_append]
  exact scheduledCopy shift shifted (fun peer => (permits peer).rebase (applyHistory_regs past m)) peers ticks

theorem schedule_queue_copy {p : Placement} {initial m t : Machine} {actual : Nat}
    {base resume : Address} {source output : Region} {events : List Discv5.Copy.RISCV64.Access}
    {layout : TranslatedMemory} {ordinary : Address → Prop}
    (entry : Entry p actual initial base) (fits : Fits p initial)
    (ready : CopyReady p initial m base source output resume)
    (loans : CopyLoans p initial base source output resume) (live : Populated m)
    (call : Discv5.Copy.RISCV64.Call (copyPC base) m t events)
    (parent : QueuePeerLoan p initial base layout ordinary)
    (peers past : List (Option (PeerWrite layout ordinary))) (ticks : peers.length = events.length) :
    ScheduledCopyPath layout ordinary (copyPC base) (applyHistory past m) peers events
      (applyHistory (peers.reverse ++ past) t) ∧ QueueState p initial t := by
  have child := Discv5.SendPacket.RISCV64.copy_entry entry fits ready loans
  refine ⟨schedule_copy_after_history child call (parent.copy entry fits ready loans) peers past ticks, ?_⟩
  obtain ⟨v, actualTrace, canonical, _, post⟩ :=
    invoke_copy RISCV64.discv5_copy.equal entry fits ready loans
  have same := Discv5.Copy.RISCV64.retires_first_unique canonical.retires call.retires
    canonical.returns call.returns canonical.first call.first
  refine ⟨same.1 ▸ post.frame, ?_⟩
  rw [actual_copy_plan child call]
  exact copy_loop_populated _ _ _ _ _ _ _ live

end Discv5.SendWhoareyou.RISCV64
