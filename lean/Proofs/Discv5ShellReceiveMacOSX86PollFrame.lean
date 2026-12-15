import Proofs.Discv5ShellReceiveMacOSX86PollResponse

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Bucket.X86_64 (spillAddress spillRegister continuation)
open Discv5.ShellReceive.X86_64.Linux (popInstruction popState)
open Discv5.Action.X86_64 (Access)

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

open Discv5.ShellReceive.MacOS.Imports (Image intelImages)
open Discv5.ShellReceive.MacOSWait (WaitPlan)
open Discv5.ShellClose.X86_64.MacOS (ripJump)

open Discv5.Bucket.X86_64 (writeN_outside read_word_unchanged)

structure PollUnchanged (sp : Val) (process : ProcessView) (a : Val) : Prop where
  record : PollApart sp a
  link : WordApart (sp - 8) a
  native : NativePollApart process sp a

theorem poll_frame {s v : Cpu} {exports : String → Val}
    {mode : WaitPlan} {poll : SocketPoll mode} {process : ProcessView} {reply : Return}
    (loans : ServiceLoans s (singlePollCall v) exports pollImport)
    (response : PollResponse poll process v.regs.rsp (pollAt exports v) reply)
    (a : Val) (safe : PollUnchanged v.regs.rsp process a) :
    reply.memory.read a = v.mem.read a := by
  obtain ⟨_, _, mem, _⟩ := service_call poll_member (by decide +kernel) loans
  rw [response.1 _ safe.native, pollAt, mem]
  refine (safe.link.read _ _).trans ?_
  refine (writeN_outside (pollFD (pollLoaded v)).mem _ _ 1 4 safe.record.flags).trans ?_
  exact writeN_outside v.mem _ _ (Value.trunc .d (pollLoaded v).regs.rax) 4 safe.record.descriptor

theorem post_context {s v t : Cpu} {exports : String → Val}
    {mode : WaitPlan} {poll : SocketPoll mode} {process : ProcessView} {reply : Return}
    (initial : Context s exports v) (post : PostPoll s exports t)
    (loans : ServiceLoans s (singlePollCall v) exports pollImport)
    (response : PollResponse poll process v.regs.rsp (pollAt exports v) reply)
    (memory : t.mem = reply.memory)
    (socket : ∀ i < 8, PollUnchanged (s.regs.rsp - 264) process
      (s.regs.rdi + BitVec.ofNat 64 i)) :
    Context s exports t := by
  refine ⟨post.live, post.forward, post.stable, post.stack, post.socket, post.event, ?_⟩
  rw [memory, post.socket, ← initial.descriptor, initial.socket]
  apply read_word_unchanged
  intro i hi
  exact poll_frame loans response _ (by rw [initial.stack]; exact socket _ hi)

def workState (s : Cpu) : Cpu := {s with regs := {s.regs with
  rsp := s.regs.rsp - 264, rbx := s.regs.rdi, r12 := s.regs.rdx}}

structure ReceiveSpace (s : Cpu) (process : ProcessView) : Prop where
  code : TextApart s.rip s.regs.rdx
  stack : StackApart s s.regs.rdx
  outside : ReturnOutside s
  valid : canonical (continuation s) = true
  target : canonical (rebaseAddress s.rip receiveImport.trampoline) = true
  errnoTarget : canonical (rebaseAddress s.rip errnoImport.trampoline) = true
  landing : canonical (s.rip + 866) = true
  idle : canonical (s.rip + 874) = true
  imports : ImportDisjoint s.rip (s.regs.rsp - 264 - 8)
  link : LinkApart s (s.regs.rsp - 264 - 8) process.errnoAddress
  buffers : Excludes s (DatagramApart (workState s) process)
  socket : ∀ i < 8, ApartBytes (s.regs.rsp - 264 + 144) (s.regs.rdi + BitVec.ofNat 64 i) 4
  grants : DatagramGrants s (workState s)

theorem Context.receive_loans {s t : Cpu} {exports : String → Val} {process : ProcessView}
    (h : Context s exports t) (space : ReceiveSpace s process) :
    DatagramLoans s t process exports ∧ DatagramGrants s t := by
  have free : Excludes s (DatagramApart t process) := by
    apply space.buffers.map
    intro a f
    constructor
    · rw [h.event]; exact f.payload
    · rw [h.stack]; exact f.sender
    · rw [h.stack]; exact f.length
    · exact f.errno
    · rw [h.stack]; exact f.link
  have data : PayloadLoans t := by
    intro i hi
    rw [h.event]
    have f := space.grants.data i hi
    constructor <;> rw [h.stack]
    · exact f.sender
    · exact f.length
    · exact f.link
  refine ⟨⟨h.stable, h.stack, ?_, ?_, space.outside, space.valid, space.target, space.errnoTarget,
      space.landing, ?_, ?_, free, ?_⟩,
    ⟨h.forward, space.grants.child, space.idle, space.grants.jump, space.grants.fields,
      space.grants.header, space.grants.packet, space.grants.padding, data, space.grants.room⟩⟩
  · rw [h.event]; exact space.code
  · rw [h.event]; exact space.stack
  · rw [h.stack]; exact space.imports
  · rw [h.stack]; exact space.link
  · rw [h.stack, h.socket]; exact space.socket

end Discv5.ShellReceive.MacOS.X86_64
