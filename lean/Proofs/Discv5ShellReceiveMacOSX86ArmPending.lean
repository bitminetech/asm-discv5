import Proofs.Discv5ShellReceiveMacOSX86SinglePending

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns validError Event received)
open Discv5.ShellReceive.X86_64.Linux (EventImage)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState Ownership Fresh reserve)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

namespace Timer.Exchange

variable {i : Input} {c : ClockReply} {due : Nat}

open Discv5.Bucket.X86_64 (continuation)

def AtArm (i : Input) (c : ClockReply) (due : Nat) (q : OpenQueue i) (abi : SetupABI)
    (tr : Trace) (v : Cpu) :=
  ∃ front mid tail u w, tr.timed = front ++ mid ++ tail ∧
    SetupRun i.s i.exports i.process i.api c i.old abi q.opened {tr with timed := front} u ∧
    u.regs.r15.toNat = due ∧ Segment i.s.rip (continuation i.s) u mid w ∧
    w.mem = registerInput i.s u ∧ Call i.s i.exports Site.arm w (armRequest i.s q.q) tail v

theorem registration_prefix (g : Loans i) (mode : waitPlan i.s c = .timer due)
    (q : OpenQueue i) (abi : SetupABI) :
    ∃ tr v, AtArm i c due q abi tr v ∧ tr.length ≤ 69 ∧
      ClockGranted i.s i.api i.rights tr.clock ∧ v.ms = none ∧
      Held i.s i.process i.old q.q 0 v.mem ∧ OwnsQueue i.old i.table q.q ∧
      Owns (reserve i.table q.q) i.req.socket := by
  have a := g.entry.layout
  obtain ⟨start,u,run,n,granted,point,tick,held,owns⟩ :=
    setup g.entry mode i.old abi q.valid q.loc q.fresh
  obtain ⟨pre,x,k,body,next,init,kept⟩ := write_timer a point held
  obtain ⟨args,w,l,prep,site,mem,keep,arg⟩ := arguments a next kept
  have call := enter site a Site.arm _ arg
  have len : (path Site.arm w).length = 2 := rfl
  have memory : w.mem = registerInput i.s u := by rw [mem,init]; rfl
  refine ⟨{start with timed := start.timed ++ (pre ++ args) ++ path Site.arm w},_,
    ⟨start.timed,_,_,u,w,rfl,run,tick,body.append prep,memory,call⟩,?_,granted,
    call.live,?_,owns,MacOSQueue.reserve_preserves_socket _ _ _ q.fresh g.socket⟩
  · simp only [Trace.length,List.length_append] at *
    omega
  · rw [call.memory]
    exact keep.keep ((QueueFrame.refl _ _ _).push a 304)

end Timer.Exchange

end Discv5.ShellReceive.MacOS.X86_64
