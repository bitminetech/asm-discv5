import Proofs.Discv5ShellReceiveARM64LinuxDatagramImage

namespace Discv5.ShellReceive.ARM64.Linux

open Arm64 Discv5.Baseline

def returnedFromReceive (socket : Socket) (before : State) (c : ReceiveCompletion) : State :=
  let trap := readyReceive socket before
  returnFromTrap trap c.result (c.memory trap)

theorem receive_call_return {table socket deadline s t} (e : Entry table socket deadline s)
    (start : Cursor s t 44) (c : ReceiveCompletion) :
    let trap := readyReceive socket t
    ∃ trace, Replay s t trace [.receive (receiveCall trap) c] (returnedFromReceive socket t c) ∧
      trace.length = 10 ∧ Cursor s (returnedFromReceive socket t c) 54 ∧
      receiveCall trap = ⟨207, socket.descriptor.toBitVec, (eventStorage s).base + 56, 1280, 64,
        localBase s + 64, localBase s + 192, 128⟩ := by
  obtain ⟨front, setup, len, pending⟩ := ready_receive_cursor e start
  have buffer : (readyReceive socket t).readReg64 .x1 = (eventStorage s).base + 56 :=
    congrArg (fun a : Address => a + 56) start.eventAddr
  have sender : (readyReceive socket t).readReg64 (.gpr 4) = localBase s + 64 :=
    congrArg (fun a : Address => a + 64) start.stack
  have lengthWord : (readyReceive socket t).readReg64 (.gpr 5) = localBase s + 192 :=
    congrArg (fun a : Address => a + 192) start.stack
  obtain ⟨recv, after⟩ := retire_receive_cursor e pending rfl buffer sender lengthWord c
  exact ⟨_, setup.append recv, by simp only [List.length_append, len, List.length_cons, List.length_nil],
    after, receive_arguments socket start.stack start.eventAddr⟩

theorem recv_failed {table socket deadline s t} (e : Entry table socket deadline s)
    (start : Cursor s t 54) (errno : UInt32) (valid : validError .linux errno)
    (raw : t.readReg64 .x0 = -(BitVec.ofNat 64 errno.toNat)) :
    ∃ trace u, Replay s t trace [] u ∧ trace.length ≤ 14 ∧
      Frame s u ∧ ReturnedABI s u ∧ EventImage s u (.idle (UInt64.ofNat errno.toNat)) := by
  have carry : (AddWithCarry64 (t.readReg64 .x0) 4095#64 false).2.c = true := by
    rw [raw]
    exact errno_positive valid.1 valid.2
  obtain ⟨front, decideRoute, two, at75⟩ := dispatch_receive e start true carry
  have neg := normalize_errno e at75.frame at75.running at75.position
  let mid := normalizedErrno (receiveRoute s t true)
  have at76 : mid.pc = pcAt s.pc 76 := by
    change pcAt s.pc 75 + 4#64 = _
    exact pc_step (by decide)
  obtain ⟨back, returned, eleven, stable, abi⟩ := idle_return e (t := mid) at75.frame at75.saved
    at75.running at75.stack at75.eventAddr at76
  have status : mid.readReg64 (.gpr 9) = (UInt64.ofNat errno.toNat).toBitVec := by
    change -t.readReg64 .x0 = _
    rw [raw, BitVec.neg_neg]
    rfl
  exact ⟨_, _, (decideRoute.append neg).append returned, by
    simp only [List.length_append, List.length_cons, List.length_nil, two, eleven]
    decide, stable, abi, idle_image (t := mid) at75.eventAddr _ status⟩

end Discv5.ShellReceive.ARM64.Linux
