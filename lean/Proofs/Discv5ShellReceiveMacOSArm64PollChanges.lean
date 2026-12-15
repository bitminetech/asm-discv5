import Proofs.Discv5ShellReceiveMacOSArm64Changes

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.ShellReceive (Datagram ReceiveRequest packetCapacity eventCapacity senderCapacity)
open Now (childState savedBase stackBase afterSaves)

open Discv5.Bucket.ARM64 (saved_length)
open Discv5.ShellReceive.MacOSWait (WaitPlan)
open Changes (Allows)

/-- Caller-owned event, save area, nested clock frame and thread-local errno. -/
def mutableByte (s : State) (process : ProcessView) (p : Address) : Prop :=
  Within (savedBase s) 272 p ∨ Within (stackBase s) 64 p ∨
    Within process.errnoAddress 4 p ∨ Within (s.readReg64 .x2) eventCapacity p

variable {s u call : State} {process : ProcessView} {samples : ClockSamples}
  {exports : String → Address} {mode : WaitPlan} {poll : SocketPoll mode} {r : ServiceReturn}

theorem stack_allowed (s : State) (p : ProcessView) :
    Allows (mutableByte s p) (savedBase s) 272 :=
  fun i hi => .inl ⟨i,hi,rfl⟩

theorem event_allowed (s : State) (p : ProcessView) :
    Allows (mutableByte s p) (s.readReg64 .x2) eventCapacity :=
  fun i hi => .inr (.inr (.inr ⟨i,hi,rfl⟩))

theorem wait_changes (p : ProcessView) (h : AtWait s u samples) :
    Changes (mutableByte s p) s.mem u.mem := by
  have frame := stack_allowed s p
  rw [h.memory]
  apply Changes.word
  · apply Changes.word
    · unfold afterSaves
      apply Changes.bytes
      · apply (Changes.refl _ _).bytes
        rw [saved_length]
        exact fun i hi => frame i (by omega)
      · rw [saved_length]
        exact fun i hi => .inr (.inl ⟨i,hi,rfl⟩)
    · exact frame.part 216 4 (by decide)
  · rw [BitVec.add_assoc]
    exact frame.part 220 4 (by decide)

theorem poll_changes (h : AtWait s u samples)
    (boundary : PollBoundary s.pc (s.readReg64 .lr) exports u call process)
    (response : PollReply poll process call r) :
    Changes (mutableByte s process) s.mem r.memory := by
  have slot := stack_allowed s process
  have sp : u.sp = savedBase s := h.saved.1
  obtain ⟨flags,errno,memory⟩ := response.writes
  rw [memory,boundary.stack,boundary.memory,sp]
  apply Changes.word
  · apply Changes.half
    · apply Changes.word
      · exact (wait_changes process h).word _ (slot.part 200 4 (by decide))
      · exact slot.part 204 4 (by decide)
    · exact slot.part 206 2 (by decide)
  · exact fun i hi => .inr (.inr (.inl ⟨i,hi,rfl⟩))

structure ReadyFrameFor (s t : State) (exports : String → Address) (process : ProcessView)
    (allowed : Address → Prop) : Prop where
  memory : Changes allowed s.mem t.mem
  stack : t.sp = savedBase s
  context : t.readReg64 (.gpr 19) = s.readReg64 .x0
  event : t.readReg64 (.gpr 21) = s.readReg64 .x2
  exit : ErrorLoans s.pc (s.readReg64 .lr) exports process t.sp (t.readReg64 (.gpr 21)) t.mem
  active : t.status = .Running
  pc : t.pc = s.pc + 720
  aligned : t.spAligned = true

abbrev ReadyFrame (s t : State) (exports : String → Address) (process : ProcessView) :=
  ReadyFrameFor s t exports process (mutableByte s process)

theorem ready_frame (abi : ABICompletion) (h : AtWait s u samples)
    (space : PollSpace s.pc (s.readReg64 .lr) exports u process)
    (boundary : PollBoundary s.pc (s.readReg64 .lr) exports u call process)
    (response : PollReply poll process call r) (ready : pollDest poll = 180) :
    ReadyFrame s (afterPoll s.pc call poll abi r) exports process := by
  obtain ⟨_,_,_,active,saved,kept,exit,_,aligned⟩ := poll_continuation abi space boundary response
  refine ⟨poll_changes h boundary response,saved.1.trans h.saved.1,
    kept.socket.trans h.context,kept.event.trans h.event,exit,active,?_,aligned⟩
  change sitePC s.pc (pollDest poll) = _
  rw [ready]
  rfl

end Discv5.ShellReceive.MacOS.ARM64
