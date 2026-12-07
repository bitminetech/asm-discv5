import Proofs.Discv5SendPacketARM64Deterministic

namespace Discv5.SendPacket.ARM64

open Arm64 Discv5.Baseline

set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

structure Shape (s : State) (trace : Transcript) : Prop where
  prologue : trace.before = enterTrace s
  epilogue : trace.after = finishTrace s
  child : ∃ after, Discv5.Action.ARM64.Completed (actionEntryState s) after trace.action
  branch : if Fits s then
    ∃ v w t, trace.payload = payloadTrace s ∧ trace.packetSetup = packetTrace s w ∧
      EndpointReady s v ∧ PacketReady s v w ∧
        Discv5.Copy.ARM64.Completed (endpointEntry s v) w trace.endpointCopy ∧
        Discv5.Copy.ARM64.Completed (copyEntryState s w) t trace.copy
    else trace.payload = [plain s 16] ∧ trace.endpointCopy = [] ∧ trace.packetSetup = [] ∧ trace.copy = []

theorem complete_shape {actual : Nat} {s t : State} {trace : Transcript}
    (action : CheckedAction) (copy : CheckedCopy) (entry : Entry actual s) (finished : Completed s t trace) :
    Shape s trace := by
  cases finished with
  | dropped start atAction _ acted zero body single _ ending returned =>
    obtain ⟨rfl, pre⟩ := replay_to_action entry start atAction
    let u := actionEntryState s
    have valid := action_caller entry
    obtain ⟨pc, live, sp, _⟩ := action.abi actual u _ _ valid acted
    have result := action.reference actual u _ _ valid acted
    have p := (action.memorySafety actual u _ _ valid acted).2.2
    have origin : ∀ a, (actionEntryState s).mem.perm a = s.mem.perm a := by
      intro a
      rw [action_memory]
      exact Discv5.Copy.ARM64.writeBytes_perm _ _ _ _
    have perms := fun (a : Address) => (p a).trans (origin a)
    obtain ⟨boundary, projected⟩ := action_result entry result perms
    have rejected : ¬Fits s := by
      intro fits
      rw [if_pos fits] at projected
      exact output_positive entry fits (projected.1.symm.trans zero)
    have expected := reject_branch entry (boundary.callerImage entry) live pc zero
    obtain ⟨state, events⟩ := replay_single_unique body expected single rfl
    rw [state] at ending
    have cursor : AfterCursor s 27 (rejectState s _) := ⟨rfl, live, boundary.saved entry, sp⟩
    obtain ⟨v, returnRun, last, _⟩ := finish entry cursor
    obtain ⟨_, post⟩ := replay_to entry ending returnRun returned last (.inl rfl)
    exact ⟨pre, post, ⟨_, acted⟩, by simp [rejected, events]⟩
  | emitted start atAction _ acted nz body atId _ endpointCopy batch atRecord _ recCopy ending returned =>
    obtain ⟨rfl, pre⟩ := replay_to_action entry start atAction
    have first := endpoint_ready action entry acted nz
    obtain ⟨rfl, beforeId⟩ := replay_to entry body first.path atId rfl (.inr (copy_outside entry))
    have second := packet_ready copy entry first endpointCopy
    obtain ⟨rfl, beforeRecord⟩ := replay_to entry batch second.path atRecord rfl (.inr (copy_outside entry))
    have copied := completed_copy copy entry second.boundary first.fits second.spec recCopy
    have cursor : AfterCursor s 27 _ := ⟨copied.resume, recCopy.2.2, copied.boundary.saved entry,
      (congrArg State.sp copied.kept).trans second.spec.sp⟩
    obtain ⟨_, returnRun, last, _⟩ := finish entry cursor
    obtain ⟨_, post⟩ := replay_to entry ending returnRun returned last (.inl rfl)
    exact ⟨pre, post, ⟨_, acted⟩, by
      rw [if_pos first.fits]
      exact ⟨_, _, _, beforeId, beforeRecord, first, second, endpointCopy, recCopy⟩⟩

end Discv5.SendPacket.ARM64
