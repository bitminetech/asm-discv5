import Proofs.Discv5ShellReceiveX86_64LinuxChildPeer

namespace Discv5.ShellReceive.X86_64.Linux

open X86 Discv5.Baseline
open Discv5.ShellSend.X86_64.Linux (patch_readN)

set_option maxRecDepth 4096

theorem child_return_patch {g table socket deadline initial child a}
    (e : Entry g table socket deadline initial) (peer : Peer initial a) (byte : BitVec 8)
    (stack : child.regs.rsp = initial.regs.rsp - 224) :
    (patch child a byte).mem.readSize .q child.regs.rsp = child.mem.readSize .q child.regs.rsp := by
  apply patch_readN
  apply peer_input peer
  intro i fit
  left
  rw [stack]
  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
    stack_span e (width := 224) (off := 0) (i := i) (by decide) (by change i < 8 at fit; omega)

private theorem first_inside {s : Cpu} {left right : List Observation}
    (inside : TraceWithin s (left ++ right)) : TraceWithin s left :=
  fun obs h => inside obs (List.mem_append.mpr (.inl h))

private theorem later_inside {s : Cpu} {left right : List Observation}
    (inside : TraceWithin s (left ++ right)) : TraceWithin s right :=
  fun obs h => inside obs (List.mem_append.mpr (.inr h))

private theorem tail_inside {s : Cpu} {head : Observation} {tail : List Observation}
    (inside : TraceWithin s (head :: tail)) : TraceWithin s tail :=
  fun obs h => inside obs (List.mem_cons.mpr (.inr h))

theorem Replay.commute {g table socket deadline initial start finish a trace effects}
    (e : Entry g table socket deadline initial) (peer : Peer initial a) (byte : BitVec 8)
    (run : Replay initial.rip (continuation initial) initial.regs.rsp start trace effects finish)
    (inside : TraceWithin initial trace) :
    Replay initial.rip (continuation initial) initial.regs.rsp (patch start a byte) trace effects
      (patch finish a byte) := by
  induction run with
  | done => exact .done _
  | @ordinary s t u trace effects i instr live running pc bytes decoded retired tail ih =>
    have granted : (Observation.user (observe s instr)).Within initial :=
      inside _ (List.mem_cons.mpr (.inl rfl))
    obtain ⟨rd, wr⟩ := granted.2.peer peer
    have meaning := decoded
    rw [bytes] at meaning
    obtain ⟨observation, stepEq⟩ := patch_user i s instr a byte meaning live rd wr
    have fetched := peer_fetch pc e.codeValid (fun h => peer.1 (.inl h)) byte
    have after := ih (tail_inside inside)
    have patches := stepEq.trans (congrArg (fun v => patch v a byte) retired)
    have steps := Replay.ordinary (s := patch s a byte) i instr live running pc
      (fetched.trans bytes) (fetched.symm ▸ decoded) patches after
    rwa [observation] at steps
  | @clock s t u trace effects clockTrace completion pc running link stack completed tail ih =>
    have childLink : Discv5.ShellNow.X86_64.Linux.continuation (patch s a byte) =
        Discv5.ShellNow.X86_64.Linux.continuation s := child_return_patch e peer byte stack
    have childRun := clock_replay_patch byte peer completed.1 (first_inside inside)
    have childDone : Discv5.ShellNow.X86_64.Linux.Finished completion (patch s a byte) (patch t a byte) clockTrace := by
      unfold Discv5.ShellNow.X86_64.Linux.Finished
      rw [childLink]
      exact ⟨childRun, completed.2⟩
    have link' : ClockResume initial.rip (Discv5.ShellNow.X86_64.Linux.continuation (patch s a byte)) := childLink.symm ▸ link
    exact .clock completion pc running link' stack childDone (ih (later_inside inside))
  | @endpoint s t u trace effects endpointTrace pc running link stack completed tail ih =>
    have childLink : Discv5.ShellEndpoint.X86_64.continuation (patch s a byte) =
        Discv5.ShellEndpoint.X86_64.continuation s := child_return_patch e peer byte stack
    have childRun := endpoint_run_patch byte peer e.endpointCodeValid completed (first_inside inside)
    exact .endpoint pc running (childLink.trans link) stack childRun (ih (later_inside inside))
  | @poll s u trace effects completion live running pc bytes number tail ih =>
    have granted : (Observation.poll s.rip (pollCall s)).Within initial :=
      inside _ (List.mem_cons.mpr (.inl rfl))
    have area : PollArea initial s := by
      refine ⟨granted.2.1, granted.2.2.1, granted.2.2.2.1, ?_, ?_⟩
      · intro nonnull i fit
        have allowed := granted.2.2.2.2 nonnull
        exact ⟨allowed.1 i fit, allowed.2.2.1 i fit⟩
      · intro nonnull i fit
        have allowed := granted.2.2.2.2 nonnull
        exact ⟨allowed.2.1 i fit, allowed.2.2.2 i fit⟩
    obtain ⟨sameCall, sameReturn⟩ := area.commutes a byte peer completion
    have fetched := (patch_fetch_span byte peer granted.1).trans bytes
    have next := ih (tail_inside inside)
    have steps := Replay.poll (s := patch s a byte) completion live running pc fetched number
      (sameReturn.symm ▸ next)
    rwa [sameCall] at steps
  | @recv s u trace effects completion live running pc bytes number tail ih =>
    have granted : (Observation.recv s.rip (recvCall s)).Within initial :=
      inside _ (List.mem_cons.mpr (.inl rfl))
    have area : RecvArea initial s :=
      ⟨granted.2.1, granted.2.2.1, granted.2.2.2.1, granted.2.2.2.2⟩
    obtain ⟨sameCall, sameReturn⟩ := area.commutes a byte peer completion
    have fetched := (patch_fetch_span byte peer granted.1).trans bytes
    have next := ih (tail_inside inside)
    have steps := Replay.recv (s := patch s a byte) completion live running pc fetched number
      (sameReturn.symm ▸ next)
    rwa [sameCall] at steps

theorem Prefix.commute {g table socket deadline initial finish a trace effects}
    (e : Entry g table socket deadline initial) (peer : Peer initial a) (byte : BitVec 8)
    (run : Prefix initial finish trace effects) (inside : TraceWithin initial trace) :
    Prefix (patch initial a byte) (patch finish a byte) trace effects := by
  have parentLink := peer_return e peer byte
  cases run with
  | caller steps =>
    apply Prefix.caller
    change Replay initial.rip (continuation (patch initial a byte)) initial.regs.rsp
      (patch initial a byte) _ _ _
    rw [parentLink]
    exact steps.commute e peer byte inside
  | @clock child _ _ _ childTrace completion called pc link stack pre =>
    have parentSteps := called.commute e peer byte (first_inside inside)
    have childLink : Discv5.ShellNow.X86_64.Linux.continuation (patch child a byte) =
        Discv5.ShellNow.X86_64.Linux.continuation child := child_return_patch e peer byte stack
    have steps := clock_replay_patch byte peer pre (later_inside inside)
    exact .clock (start := patch child a byte) completion (parentLink.symm ▸ parentSteps) pc (childLink.symm ▸ link)
      stack (childLink.symm ▸ steps)
  | @endpoint child _ _ _ childTrace called pc link stack pre =>
    have parentSteps := called.commute e peer byte (first_inside inside)
    have childLink : Discv5.ShellEndpoint.X86_64.continuation (patch _ a byte) =
        Discv5.ShellEndpoint.X86_64.continuation _ := child_return_patch e peer byte stack
    have steps := endpoint_segment_patch byte peer e.endpointCodeValid pre (later_inside inside)
    exact .endpoint (start := patch child a byte) (parentLink.symm ▸ parentSteps) pc (childLink.trans link) stack steps

end Discv5.ShellReceive.X86_64.Linux
