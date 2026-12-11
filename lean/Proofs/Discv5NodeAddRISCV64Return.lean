import Proofs.Discv5NodeAddRISCV64Prepare
import Proofs.Discv5NodeAddRISCV64LocalStackSafety
import Proofs.Discv5NodeAddRISCV64Branch
import Proofs.Discv5BucketRISCV64Return

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement savedGpr saved_put put_replace)

set_option maxRecDepth 50000
set_option maxHeartbeats 4000000

private def deallocateSite : SiteIndex := ⟨123, by decide⟩
private def returnSite : SiteIndex := ⟨124, by decide⟩

def deallocated (s t : Machine) (base : Address) : Machine :=
  put (put (put t .nextPC (base + 352#64)) .x2 (stackPointer s)) .PC (base + 352#64)

private theorem deallocate {p : Placement} {s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t)
    (pc : t.regs.get? .PC = some (sitePC base deallocateSite))
    (sp : t.regs.get? .x2 = some (localStack s).base) :
    NativeStep base t (observed t (sitePC base deallocateSite) (siteAt deallocateSite))
      (deallocated s t base) := by
  have effect := add_register_immediate entry frame deallocateSite pc (.Regidx 2) (.Regidx 2)
    144 (localStack s).base rfl sp
  have pointer : (localStack s).base + (144 : BitVec 12).signExtend 64 = stackPointer s := by
    change stackPointer s - 144#64 + 144#64 = stackPointer s
    exact BitVec.sub_add_cancel _ _
  have next : fallPC base deallocateSite = base + 352#64 := by
    change base + 350#64 + 2#64 = base + 352#64
    rw [BitVec.add_assoc]
    rfl
  rw [pointer, registerStep, next] at effect
  exact effect

private theorem return_link {p : Placement} {s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t)
    (pc : t.regs.get? .PC = some (sitePC base returnSite))
    (link : t.regs.get? .x1 = some (continuation s)) :
    NativeStep base t (observed t (sitePC base returnSite) (siteAt returnSite))
      (branchState t (continuation s)) := by
  let ready := put t .nextPC (fallPC base returnSite)
  obtain ⟨compressed, noLandingPad⟩ := entry.platform.profile ready (frame.put .nextPC _ rfl).1.1
  have aligned := halfword_aligned_of_toNat _ entry.linkAligned
  have native := run_link_return ready (continuation s) (fallPC base returnSite)
    ((read_put_other _ _ _ _ (by decide)).trans link) (read_put _ _ _) aligned compressed noLandingPad
  have effect : (Discv5.NodeFind.RISCV64.executeScalar (siteAt returnSite).scalar).run ready =
      .ok (.Retire_Success ()) (put t .nextPC (continuation s)) := by
    change (execute_JALR 0 (.Regidx 1) (.Regidx 0)).run ready = _
    simpa only [ready, put_replace] using native
  exact retire_at returnSite entry frame pc effect (read_put _ _ _)

def nodeAddReturnTrace (s t : Machine) (base : Address) : List Discv5.Bucket.RISCV64.Access :=
  epilogueTrace s t base 13 (by decide) ++ [quietEvent base deallocateSite,quietEvent base returnSite]

theorem exit_node_add_exact {p : Placement} {s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t)
    (pc : t.regs.get? .PC = some (restorePC base 0)) (sp : t.regs.get? .x2 = some (localStack s).base)
    (words : SavedImage p s t) :
    ∃ (final : Machine) (trace : List Discv5.Bucket.RISCV64.Access),
      Replay base (continuation s) t trace final ∧ trace.length = 15 ∧ Frame p s final ∧
      final.regs.get? .PC = some (continuation s) ∧
      final.regs.get? .x10 = t.regs.get? .x10 ∧
      final.regs.get? .x2 = s.regs.get? .x2 ∧
      (∀ i < 13, savedGpr final i = savedGpr s i) ∧ final.mem = t.mem ∧
      (SafeReplay p s base t trace final ∧ PeerReplay p s base t trace final) ∧ trace = nodeAddReturnTrace s t base := by
  let spill := restored s t base 13
  let popped := deallocated s spill base
  let final := branchState popped (continuation s)
  have certified := restore_safe entry frame pc sp words 13 (by decide)
  have frameRestored : Frame p s spill := restored_frame frame 13
  have stackRestored : spill.regs.get? .x2 = some (localStack s).base :=
    (restored_keep s t base 13 .x2 (.inl rfl)).trans sp
  have atRelease : spill.regs.get? .PC = some (sitePC base deallocateSite) := restored_pc pc 13
  have release := deallocate entry frameRestored atRelease stackRestored
  have framePopped : Frame p s popped :=
    ((frameRestored.put .nextPC _ rfl).put .x2 _ rfl).put .PC _ rfl
  have saved (i : Nat) (fit : i < 13) : savedGpr popped i = savedGpr s i := by
    unfold popped deallocated
    rw [saved_put .PC _ _ (.inl rfl), saved_put .x2 _ _ (.inr (.inr rfl)),
      saved_put .nextPC _ _ (.inr (.inl rfl))]
    exact restored_saved entry 13 i (by decide) fit
  have link : popped.regs.get? .x1 = some (continuation s) := (saved 0 (by decide)).trans entry.linkReg
  have atReturn : popped.regs.get? .PC = some (sitePC base returnSite) := read_put _ _ _
  have last := return_link entry framePopped atReturn link
  have releaseGrant := granted_caller (t := spill) entry deallocateSite
    (fun a w seen => by change none = some (a,w) at seen; contradiction)
    (fun a w seen => by change none = some (a,w) at seen; contradiction)
  have returnGrant := granted_caller (t := popped) entry returnSite
    (fun a w seen => by change none = some (a,w) at seen; contradiction)
    (fun a w seen => by change none = some (a,w) at seen; contradiction)
  have poppedSP : popped.regs.get? .x2 = some (stackPointer s) := by
    unfold popped deallocated
    rw [read_put_other _ _ _ _ (by decide),read_put]
  have finalSP : final.regs.get? .x2 = some (stackPointer s) := by
    unfold final branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    exact poppedSP
  have safeFinishing := SafeReplay.next
    ⟨stack_at_depth entry (n := 144) (by decide) stackRestored,frameRestored⟩
    releaseGrant (caller_running entry deallocateSite atRelease) release
    (.next ⟨stack_at_depth entry (n := 0) (by decide) (by simpa using poppedSP),framePopped⟩
      returnGrant (caller_running entry returnSite atReturn) last
      (.done ⟨stack_at_depth entry (n := 0) (by decide) (by simpa using finalSP),
        branch_frame framePopped _⟩))
  have peerFinishing := PeerReplay.callerLocal entry deallocateSite frameRestored atRelease rfl rfl release
    (PeerReplay.callerLocal entry returnSite framePopped atReturn rfl rfl last (.done _))
  have complete := certified.1.append safeFinishing
  refine ⟨final, _, complete.replay, by rw [List.length_append,epilogue_length]; rfl,
    branch_frame framePopped _, read_put _ _ _, ?_, ?_, ?_, restored_mem s t base 13, ⟨complete, certified.2.append peerFinishing⟩,rfl⟩
  · unfold final popped branchState deallocated
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact restored_keep s t base 13 .x10 (.inr rfl)
  · unfold final popped branchState deallocated
    rw [read_put_other _ _ _ _ (by decide), read_put_other _ _ _ _ (by decide),
      read_put_other _ _ _ _ (by decide), read_put, entry.stackReg]
  · intro i fit
    unfold final branchState
    rw [saved_put .PC _ _ (.inl rfl), saved_put .nextPC _ _ (.inr (.inl rfl))]
    exact saved i fit

theorem exit_node_add {p : Placement} {s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t)
    (pc : t.regs.get? .PC = some (restorePC base 0)) (sp : t.regs.get? .x2 = some (localStack s).base)
    (words : SavedImage p s t) :
    ∃ (final : Machine) (trace : List Discv5.Bucket.RISCV64.Access),
      Replay base (continuation s) t trace final ∧ trace.length = 15 ∧ Frame p s final ∧
      final.regs.get? .PC = some (continuation s) ∧
      final.regs.get? .x10 = t.regs.get? .x10 ∧
      final.regs.get? .x2 = s.regs.get? .x2 ∧
      (∀ i < 13, savedGpr final i = savedGpr s i) ∧ final.mem = t.mem ∧
      (SafeReplay p s base t trace final ∧ PeerReplay p s base t trace final) := by
  obtain ⟨final,trace,ran,length,stable,returned,result,stack,saved,memory,safety,_⟩ :=
    exit_node_add_exact entry frame pc sp words
  exact ⟨final,trace,ran,length,stable,returned,result,stack,saved,memory,safety⟩

end Discv5.NodeAdd.RISCV64
