import Proofs.Discv5ShellReceiveX86_64WindowsReceive

namespace Discv5.ShellReceive.X86_64.Windows

open X86 Discv5.Baseline Discv5.ShellReceive.WindowsBoundary
open Discv5.ShellNow.X86_64.Windows (Completion)

set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

private def jumpReceiveFailure : Instr := ⟨.jcc .e 97, 2⟩
private def saveReceivedLength : Instr := ⟨.mov .d (.reg .r14) (.reg .rax), 3⟩

theorem dispatch_receive {g api table socket deadline owner s}
    (entry : Entry g api table socket deadline owner) (stable : Frame owner s)
    (live : s.ms = none) (pc : s.rip = owner.rip + 0xb1)
    (c : ReceiveCompletion socket) (status : s.regs.rax.truncate 32 = c.status) :
    ∃ (out : Cpu) (trace : List Trace),
      Replay g api owner socket s c.lastError trace [] out c.lastError ∧
      out.rip = (Site.wrapper (if c.status = -1 then ⟨68, by decide⟩ else ⟨44, by decide⟩)).pc owner.rip ∧
      trace.length = (if c.status = -1 then 2 else 3) ∧ out.ms = none ∧ out.mem = s.mem ∧
      out.regs.rsp = s.regs.rsp ∧ out.regs.r12 = s.regs.r12 ∧
      (c.status ≠ -1 → out.regs.r14 = c.status.zeroExtend 64) ∧ out.flags.df = s.flags.df := by
  let a := step compareFailure s
  let b := step jumpReceiveFailure a
  have aState : a = _ := cmp_failure s live
  have aLive : a.ms = none := by rw [aState]; exact live
  have aMem : a.mem = s.mem := by rw [aState]
  have aPC : a.rip = (Site.wrapper ⟨42, by decide⟩).pc owner.rip := by
    rw [aState, pc]
    simp only [Site.pc, BitVec.add_assoc]
    rfl
  have predicate : Cc.e.eval a.flags = (c.status == -1) := by
    rw [aState]
    change Cc.e.eval (Flags.sub .d (Value.trunc .d s.regs.rax) (Value.trunc .d (-1)) s.flags) = _
    rw [failure_taken, status]
  have target : canonical (a.rip + 2 + 97) = true := by
    rw [aPC]
    simp only [Site.pc, BitVec.add_assoc]
    exact poll_target_canonical entry 279 (by decide)
  have bState : b = {a with rip := if c.status == -1 then a.rip + 2 + 97 else a.rip + 2} := by
    change step jumpReceiveFailure a = _
    rw [jumpReceiveFailure, step_jcc .e 97 aLive (fun _ => target), predicate]
    rfl
  have bLive : b.ms = none := by rw [bState]; exact aLive
  have bMem : b.mem = s.mem := by rw [bState]; exact aMem
  have bRegs : b.regs = s.regs := by rw [bState, aState]
  have bDF : b.flags.df = s.flags.df := by rw [bState, aState]; rfl
  have first := poll_branch_step entry stable ⟨41, by decide⟩ live pc compareFailure
    (by decide +kernel) rfl rfl c.lastError
  have second := poll_branch_step entry (frame_with_same_mem stable aMem)
    ⟨42, by decide⟩ aLive aPC jumpReceiveFailure (by decide +kernel) rfl rfl c.lastError
  by_cases failed : c.status = -1
  · refine ⟨b, _, first.append second, ?_, by simp [failed], bLive, bMem,
      congrArg Regs.rsp bRegs, congrArg Regs.r12 bRegs, fun h => False.elim (h failed), bDF⟩
    rw [if_pos failed, bState, aPC]
    simp only [failed, beq_self_eq_true, if_true, Site.pc, BitVec.add_assoc]
    rfl
  · have bPC : b.rip = (Site.wrapper ⟨43, by decide⟩).pc owner.rip := by
      rw [bState, aPC]
      simp only [beq_iff_eq, if_neg failed, Site.pc, BitVec.add_assoc]
      rfl
    have third := poll_branch_step entry (frame_with_same_mem stable bMem)
      ⟨43, by decide⟩ bLive bPC saveReceivedLength (by decide +kernel) rfl rfl c.lastError
    let out := step saveReceivedLength b
    have low (word : Val) : Value.trunc .d word = (word.truncate 32).zeroExtend 64 := by
      simp only [Value.trunc, Size.mask]
      bv_decide
    have size : Value.trunc .d b.regs.rax = c.status.zeroExtend 64 := by
      rw [low, bRegs, status]
    have outState : out = {b with regs := {b.regs with r14 := c.status.zeroExtend 64}, rip := b.rip + 3} := by
      change step saveReceivedLength b = _
      rw [← size]
      simp [saveReceivedLength, step, wellFormed2, Operand.isMem, Cpu.stopped, bLive, Cpu.getReg,
        Cpu.setReg, Cpu.setRip, Cpu.readOperand, Cpu.writeOperand, Regs.get, Regs.set, Value.writeView,
        Value.trunc, Size.mask, BitVec.and_assoc]
    refine ⟨out, _, (first.append second).append third, ?_, by simp only [if_neg failed, List.length_append, List.length_cons, List.length_nil], ?_, ?_, ?_, ?_, fun _ => ?_, ?_⟩
    · rw [if_neg failed, outState, bPC]
      simp only [Site.pc, BitVec.add_assoc]
      rfl
    · rw [outState]; exact bLive
    · rw [outState]; exact bMem
    · rw [outState]
      exact bRegs ▸ rfl
    · rw [outState]
      exact bRegs ▸ rfl
    · rw [outState]
    · rw [outState]; exact bDF

theorem reaches_receive {g api table socket deadline owner}
    (entry : Entry g api table socket deadline owner) (first pollRegisters : Completion)
    (flags : BitVec 16) (nonzero : flags ≠ 0) :
    ∃ (s : Cpu) (trace : List Trace) (args : PollCall),
      Replay g api owner socket owner none trace [.clock first, .poll args (.signaled flags nonzero) pollRegisters] s none ∧
      args.arguments socket (firstInterval deadline first) ∧ trace.length ≤ 44 ∧
      Frame owner s ∧ SavedRegisters owner s ∧ s.ms = none ∧ s.regs.rsp = localBase owner ∧
      s.rip = owner.rip + 121#64 ∧ s.regs.rbx = (context owner).base ∧
      s.regs.r12 = (event owner).base ∧ s.flags.df = false := by
  let c : PollCompletion := .signaled flags nonzero
  obtain ⟨t, _, initial, initLen, stable, saved, live, sp, pc, src, _, output, timeout, _, direction⟩ :=
    reaches_poll_setup entry first
  obtain ⟨a, _, args, poll, reads, len, aLive, aPC, aSP, aStatus, aFrame, aSaved, aOutput, _, _, aContext, aDF⟩ :=
    poll_native_return entry stable live sp src pc (firstInterval deadline first) timeout
      (WindowsWait.interval_fits _ _) pollRegisters c saved
  obtain ⟨s, ts, choose, sPC, chooseLen, sLive, regs, memory, sDF⟩ := poll_dispatch entry aFrame aLive aPC c aStatus
  change ts.length = 5 at chooseLen
  have saved : SavedRegisters owner s := by simpa only [SavedRegisters, memory] using aSaved
  exact ⟨s, _, args, (initial.append poll).append choose, reads,
    by simp only [List.length_append, len, chooseLen]; omega, frame_with_same_mem aFrame memory, saved,
    sLive, (congrArg Regs.rsp regs).trans aSP, sPC, (congrArg Regs.rbx regs).trans (aContext.trans src),
    (congrArg Regs.r12 regs).trans (aOutput.trans output), sDF.trans (aDF.trans direction)⟩

theorem execute_receive_failure {g api table socket deadline owner}
    (entry : Entry g api table socket deadline owner) (first pollRegisters receiveRegisters errorRegisters : Completion)
    (flags : BitVec 16) (nonzero : flags ≠ 0) (c : ReceiveCompletion socket) {e : UInt32}
    (failure : c.lastError = some e) :
    ∃ out trace pollArgs recvArgs,
      Replay g api owner socket owner none trace
        [.clock first, .poll pollArgs (.signaled flags nonzero) pollRegisters, .receive recvArgs c receiveRegisters,
          .lastError e errorRegisters] out none ∧
      pollArgs.arguments socket (firstInterval deadline first) ∧ recvArgs.arguments socket ∧
      trace.length ≤ 74 ∧ Returned owner out ∧ out.mem.readSize .q (event owner).base = 24 ∧
      out.mem.readSize .q ((event owner).base + 8) = 8 ∧
      out.mem.readSize .q ((event owner).base + 16) = e.toBitVec.zeroExtend 64 := by
  have failed : c.status = -1 := by
    cases reply : c.reply <;> simp_all [ReceiveCompletion.lastError, ReceiveCompletion.status]
  have valid (t : Cpu) : receiveSenderValid t c := by
    unfold receiveSenderValid
    cases reply : c.reply <;> simp_all [ReceiveCompletion.lastError]
  obtain ⟨s, _, pollArgs, initial, reads, initLen, frame, saved, live, sp, pc, src, output, _⟩ :=
    reaches_receive entry first pollRegisters flags nonzero
  let call := receiveAPIState api owner s
  let next := nativeReturn receiveRegisters c.status (receiveMemory c call) call
  obtain ⟨_, recv, args, len, nextLive, nextPC, nextSP, status, nextFrame, nextSaved, nextOutput⟩ :=
    receive_native_return entry frame live sp src pc output saved receiveRegisters c (valid call)
  obtain ⟨t, _, choose, tPC, chooseLen, tLive, tMem, tSP, tOutput, _, _⟩ :=
    dispatch_receive (s := next) entry nextFrame nextLive nextPC c status
  have tSaved : SavedRegisters owner t := by simpa only [SavedRegisters, tMem] using nextSaved
  rw [if_pos failed] at tPC chooseLen
  obtain ⟨out, _, close, closeLen, returned, size, tag, diagnostic⟩ :=
    publish_native_error entry (frame_with_same_mem nextFrame tMem) tLive (tSP.trans nextSP) tPC
      (tOutput.trans nextOutput) tSaved e (c.lastError_valid failure) errorRegisters
  have chosen := recv.append choose
  rw [failure] at chosen
  exact ⟨out, _, pollArgs, receiveCall call, (initial.append chosen).append close, reads,
    args, by simp only [List.length_append, len, chooseLen, closeLen]; omega, returned, size, tag, diagnostic⟩

end Discv5.ShellReceive.X86_64.Windows
