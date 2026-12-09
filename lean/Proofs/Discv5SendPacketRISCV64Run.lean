import Models.Discv5SendPacketRISCV64Replay
import Proofs.Discv5SendPacketRISCV64PacketMemory

namespace Discv5.SendPacket.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement Access savedGpr stackPointer view patchWord)

set_option Elab.async false
set_option maxRecDepth 6500
set_option maxHeartbeats 2500000

theorem dropped_path {p : Placement} {s t : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (post : ActionReturned p s t base) (short : ¬Fits p s) :
    BodyReplay base (link s) t [event base 24] (afterBranch base t 35) ∧
      ReturnReady p s (afterBranch base t 35) base := by
  have result := action_invocation_result entry post
  rw [if_neg short] at result
  have branch := output_branch entry (action_frame entry post) post.pc result.1
  dsimp only at branch
  simp (config := {decide := true}) only [↓reduceIte] at branch
  refine ⟨branch.1, ⟨read_put _ _ _, ?_, branch.2, ?_⟩⟩
  · exact (read_put_other _ .PC .x2 _ (by decide)).trans ((read_put_other _ .nextPC .x2 _ (by decide)).trans post.sp)
  · intro a owns
    exact action_stack_cells entry post a owns

structure Execution (p : Placement) (s t : Machine) (base : Address) : Prop where
  frame : Frame p s t
  stack : t.regs.get? .x2 = s.regs.get? .x2
  registers : ∀ i < 13, savedGpr t i = savedGpr s i
  result : ∀ destination padding packet, Inputs p s destination padding packet → Result p s t destination padding packet
  unwritten : Unwritten p s t

structure TraceShape (p : Placement) (s : Machine) (base : Address) (trace : Transcript) : Prop where
  start : trace.before = enterActionTrace s base
  finish : trace.after = returnTrace s base
  action : ∃ t, Discv5.Action.RISCV64.Completed (actionPC base) (actionStart p s base) t trace.action
  tail : if Fits p s then
    trace.identifier = endpointTrace base ∧ trace.record = packetTrace p s base ∧
      ∃ c w d x, CopyReady p s c base (targetRegion s) (destinationEndpoint p s) (endpointResume base) ∧
        Discv5.Copy.RISCV64.Call (copyPC base) c w trace.copyId ∧
        CopyReady p s d base (recordLoan p s) (destinationData p s) (copyResume base) ∧
        Discv5.Copy.RISCV64.Call (copyPC base) d x trace.copyRecord
    else trace.identifier = [event base 24] ∧ trace.record = [] ∧ trace.copyId = [] ∧ trace.copyRecord = []

private theorem return_execution {p : Placement} {s u : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (frame : Frame p s (returned s u base))
    (result : ∀ destination padding packet, Inputs p s destination padding packet →
      Result p s (returned s u base) destination padding packet)
    (unwritten : Unwritten p s (returned s u base)) : Execution p s (returned s u base) base := by
  refine ⟨frame, ?_, fun i hi => returned_saved entry i hi, result, unwritten⟩
  unfold returned released
  rw [read_put_other _ .PC .x2 _ (by decide), read_put_other _ .nextPC .x2 _ (by decide),
    read_put_other _ .PC .x2 _ (by decide), read_put, entry.stackReg]

private theorem spills_length (s : Machine) (base : Address) (n : Nat) (fit : n ≤ 13) :
    (spillsTrace s base n fit).length = 1 + n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [spillsTrace, List.length_append, ih (by omega)]; rfl

private theorem enter_length (s : Machine) (base : Address) : (enterActionTrace s base).length = 24 := by
  rw [enterActionTrace, prepareTrace, List.length_append, List.length_append, spills_length]
  rfl

private theorem return_length (s : Machine) (base : Address) : (returnTrace s base).length = 15 := rfl

theorem run {p : Placement} {s : Machine} {actual : Nat} {base : Address}
    (action : CheckedAction) (copy : CheckedCopy) (entry : Entry p actual s base) :
    ∃ t trace, Completed base s t trace ∧ trace.length ≤ 18000 ∧ Execution p s t base ∧ TraceShape p s base trace := by
  classical
  obtain ⟨first, ready⟩ := prepare_action entry
  obtain ⟨v, actionTrace, called, actionLen, post⟩ := action_run action entry
  by_cases fits : Fits p s
  · obtain ⟨c, endpointPath, cReady, regs, saved, memC⟩ := prepare_endpoint_copy entry post fits
    have cLoans := endpoint_loans entry fits
    obtain ⟨w, cTrace, cCall, cLen, cPost⟩ := invoke_copy copy entry fits cReady cLoans
    obtain ⟨d, packetPath, dReady, stackD, memD⟩ := prepare_packet_copy entry fits regs saved cPost
    have dLoans := data_loans entry fits
    obtain ⟨x, dTrace, dCall, dLen, dPost⟩ := invoke_copy copy entry fits dReady dLoans
    have output := action_invocation_result entry post
    rw [if_pos fits] at output
    have nonzero : v.regs.get? .x10 ≠ some 0#64 :=
      fun eq => nonzero_action_output entry fits (Option.some.inj (output.1.symm.trans eq))
    have returns : ReturnReady p s x base :=
      ⟨dPost.pc, dPost.sp, dPost.frame, dPost.stack entry fits dLoans stackD⟩
    obtain ⟨finish, frame⟩ := return_path entry returns
    let t := returned s x base
    have live : t.regs.get? .PC = some (link s) := read_put _ _ _
    have done := Completed.emitted first ready.pc (action_link ready) called nonzero endpointPath cReady.pc
      (copy_region_arguments cReady cLoans).2.2 cCall packetPath dReady.pc
      (copy_region_arguments dReady dLoans).2.2 dCall finish live
    have intact : Unwritten p s t := by
      intro phys outside privateOutput
      change (returned s x base).mem[phys.toNat]? = _
      rw [returned_mem]
      have sliceOut (r : Region) (slice : ∀ a, r.Contains a → (outputRegion p s).Contains a) :
          ¬(∃ a, r.Contains a ∧ phys = p.physical a) :=
        fun ⟨a, owns, eq⟩ => privateOutput ⟨a, .inl (slice a owns), eq.symm⟩
      rw [dPost.outside phys (sliceOut _ dLoans.destinationWrite), memD]
      rw [let_length_unchanged entry fits (fun i hi eq =>
        privateOutput ⟨_, .inl ((length_slot entry fits).1 i hi), eq.symm⟩)]
      rw [cPost.outside phys (sliceOut _ cLoans.destinationWrite), memC]
      exact (output.2.2.2 phys (fun ⟨a, owns, eq⟩ => outside ⟨a, .inr owns, eq⟩) privateOutput).trans
        (action_memory entry (fun a owns eq => outside ⟨a, .inl owns, eq⟩))
    have result : ∀ destination padding packet, Inputs p s destination padding packet →
        Result p s t destination padding packet := by
      intro destination padding packet inputs
      unfold Result expected reference
      rw [inputs.packetLength, Action.reference_fits fits]
      dsimp only [Option.map]
      refine ⟨?_, intact⟩
      have published := replay_publishes entry fits post cReady.frame dReady.frame cPost dPost memC memD inputs
      have viewEq : view p t = view p x := by unfold t view; rw [returned_mem]
      unfold Published at published ⊢
      rwa [viewEq]
    refine ⟨t, _, done, ?_, return_execution entry frame result intact, rfl, rfl, ⟨v, called⟩, ?_⟩
    · simp only [Transcript.length, Transcript.body, Transcript.copy, List.length_append,
        enter_length, return_length, endpointTrace, packetTrace, List.length_cons, List.length_nil]
      change cTrace.length = 226 at cLen
      change dTrace.length = 7 * packetLength p s + 2 at dLen
      have limit := entry.cacheLimit
      omega
    · rw [if_pos fits]
      exact ⟨rfl, rfl, c, w, d, x, cReady, cCall, dReady, dCall⟩
  · obtain ⟨branch, ending⟩ := dropped_path entry post fits
    obtain ⟨finish, frame⟩ := return_path entry ending
    have outcome := action_invocation_result entry post
    rw [if_neg fits] at outcome
    let t := returned s (afterBranch base v 35) base
    have live : t.regs.get? .PC = some (link s) := read_put _ _ _
    have done := Completed.dropped first ready.pc (action_link ready) called outcome.1 branch rfl ending.pc finish live
    have rollback : ∀ phys, ¬privatePhysical p s phys → t.mem[phys.toNat]? = s.mem[phys.toNat]? := by
      intro phys outside
      change (returned s (afterBranch base v 35) base).mem[phys.toNat]? = _
      rw [returned_mem]
      exact (outcome.2 phys (fun ⟨a, owns, eq⟩ => outside ⟨a, .inr owns, eq⟩)).trans
        (action_memory entry (fun a owns eq => outside ⟨a, .inl owns, eq⟩))
    have result : ∀ destination padding packet, Inputs p s destination padding packet →
        Result p s t destination padding packet := by
      intro destination padding packet inputs
      unfold Result expected reference
      rw [inputs.packetLength, Action.reference_short (Nat.lt_of_not_ge fits)]
      exact rollback
    refine ⟨t, _, done, ?_, return_execution entry frame result (fun a h _ => rollback a h), rfl, rfl, ⟨v, called⟩, ?_⟩
    · simp only [Transcript.length, Transcript.body, Transcript.copy, List.length_append,
        enter_length, return_length, List.length_cons, List.length_nil]
      omega
    · rw [if_neg fits]
      exact ⟨rfl, rfl, rfl, rfl⟩

end Discv5.SendPacket.RISCV64
