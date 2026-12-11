import Proofs.Discv5ShellReceiveARM64LinuxArguments

namespace Discv5.ShellReceive.ARM64.Linux

open Arm64 Discv5.Baseline

set_option maxHeartbeats 800000

structure ReturnedABI (s t : State) : Prop where
  stack : t.sp = s.sp
  resumed : t.pc = continuation s
  status : t.status = .Running
  result : t.readReg64 .x0 = 0
  x19 : t.readReg64 (.gpr 19) = s.readReg64 (.gpr 19)
  x20 : t.readReg64 (.gpr 20) = s.readReg64 (.gpr 20)
  x21 : t.readReg64 (.gpr 21) = s.readReg64 (.gpr 21)
  x22 : t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22)
  x23 : t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23)
  x24 : t.readReg64 (.gpr 24) = s.readReg64 (.gpr 24)
  x29 : t.readReg64 (.gpr 29) = s.readReg64 (.gpr 29)
  lr : t.readReg64 .lr = s.readReg64 .lr

theorem abi_at_return {s t : State} (saved : Saved s t) (stack : t.sp = localBase s)
    (running : t.status = .Running) :
    ReturnedABI s (returnState t) := by
  rcases restored_abi saved stack with ⟨sp, pc, result, x19, x20, x21, x22, x23, x24, x29, lr⟩
  exact ⟨sp, pc, running, result, x19, x20, x21, x22, x23, x24, x29, lr⟩

theorem idle_return {table socket deadline s t} (e : Entry table socket deadline s)
    (stable : Frame s t) (saved : Saved s t) (running : t.status = .Running)
    (stack : t.sp = localBase s) (eventAddr : t.readReg64 (.gpr 21) = (eventStorage s).base)
    (pc : t.pc = pcAt s.pc 76) :
    ∃ trace, Replay s t trace [] (returnState (idlePublished t)) ∧
      trace.length = 11 ∧ Frame s (returnState (idlePublished t)) ∧ ReturnedABI s (returnState (idlePublished t)) := by
  obtain ⟨front, published, length, memory, at81⟩ := publish_idle e stable running eventAddr pc
  have sizeReg : Saved s (idleSize t) := saved_same_memory rfl saved
  have size : Saved s (idleSizeStored t) := saved_putEvent e sizeReg eventAddr 0 (by decide) 10
  have kindReg : Saved s (idleKind t) := saved_same_memory rfl size
  have kind : Saved s (idleKindStored t) := saved_putEvent e kindReg eventAddr 8 (by decide) 10
  have all : Saved s (idlePublished t) :=
    saved_putEvent e kind eventAddr 16 (by decide) 9
  obtain ⟨back, returned, tailLen⟩ := epilogue e memory running stack at81
  exact ⟨_, published.append returned, by simp only [List.length_append, length, tailLen],
    frame_same_memory rfl memory, abi_at_return all stack running⟩

theorem datagram_return {table socket deadline s t} (e : Entry table socket deadline s)
    (stable : Frame s t) (saved : Saved s t) (running : t.status = .Running)
    (stack : t.sp = localBase s) (eventAddr : t.readReg64 (.gpr 21) = (eventStorage s).base)
    (pc : t.pc = pcAt s.pc 62) (size : (t.readReg64 (.gpr 22)).toNat ≤ 1280) :
    ∃ trace u, Replay s t trace [] u ∧
      trace.length ≤ 45 ∧ Frame s u ∧ ReturnedABI s u ∧
      u.mem = padMemory s (datagramHeader t).mem
        (56 + (t.readReg64 (.gpr 22)).toNat) (tailPadding (t.readReg64 (.gpr 22)).toNat) := by
  obtain ⟨front, mid, published, length, memory, saved', stack', run', at81, writes⟩ :=
    pad_datagram e stable saved running stack eventAddr pc size
  obtain ⟨back, returned, tailLen⟩ := epilogue e memory run' stack' at81
  exact ⟨_, returnState mid, published.append returned,
    by simp only [List.length_append, tailLen]; omega,
    frame_same_memory rfl memory, abi_at_return saved' stack' run', writes⟩

end Discv5.ShellReceive.ARM64.Linux
