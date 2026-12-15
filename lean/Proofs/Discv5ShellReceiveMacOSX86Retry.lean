import Proofs.Discv5ShellReceiveMacOSX86SelectError

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Bucket.X86_64 (spillAddress continuation read_word_unchanged writeN_outside)
open Discv5.Action.X86_64 (Access)
open Discv5.ShellReceive.MacOS.Imports (Image intelImages)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState)
open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns validError)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

namespace Timer

variable {s u v w : Cpu} {exports : String → Val} {process : ProcessView}
    {m n o : Mem} {pc : Nat} {op : Service}


open Discv5.ShellReceive.X86_64.Linux (EventImage)
open Discv5.ShellReceive.MacOSQueue (Ownership Fresh reserve)
variable {api : Val} {rights : Clock.Rights} {req : ReceiveRequest} {c : ClockReply}
  {due : Nat} {old : CancelState} {r : QueueOutput} {q : Queue}

variable {origin : Nat} {reg : Registration origin due}

variable {bitmap : Val}

variable {poll : PairPollResult due origin} {socket flags : BitVec 16}


open Discv5.ShellReceive (Event)
variable {event : Event}

open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellReceive (received)
variable {g : Grants} {table : DescriptorTable}

variable {p x y : Val} {size : Nat}


structure Fallback (c : ClockReply) (due : Nat) (q : Queue) where
  old : CancelState
  abi : ExitABI
  opened : QueueOutput
  valid : opened.opened q
  reg : Registration c.value.toNat due
  result : RegisterOutput reg
  receipt : reg.copyout = some (registrationReceipt 0)
  flags : BitVec 16
  nonzero : flags ≠ 0
  unreliable : flags ≠ 1
  output : PairOutput (PairPollResult.unreliableQueue (due := due) (origin := c.value.toNat)
    flags nonzero unreliable)
  choice : SetABI

structure RetryLoans (s : Cpu) (exports : String → Val) (p : ProcessView) (api : Val)
    (rights : Clock.Rights) (req : ReceiveRequest) (table : DescriptorTable) (q : Queue) : Prop where
  entry : Entry s exports p api rights req
  targets : Targets s
  set : SetTargets s
  loc : Location s p q
  fresh : Fresh table q
  owner : Owns table req.socket
  capacity : ∃ size, LiveTable (reserve table q) size

def RetryRun (s : Cpu) (exports : String → Val) (p : ProcessView) (api : Val)
    (r : Fallback c due q) (tr : Trace) (v : Cpu) :=
  ThroughPoll s exports p api c r.old r.abi.poll r.opened q r.result r.output tr v

theorem retry (e : RetryLoans s exports process api rights req table q)
    (mode : waitPlan s c = .timer due) (r : Fallback c due q) :
    ∃ tr v size, RetryRun s exports process api r tr v ∧ tr.length ≤ 91 ∧
      ClockGranted s api rights tr.clock ∧ At s exports v 429 ∧ Held s process r.old q 0 v.mem ∧
      v.mem.readSize .d (sp s+152) = socketWord s ∧ PairBounds (socketWord s) q.fd.toBitVec size ∧
      v.regs.r13 = 0 ∧ v.regs.r14 = 0 ∧ Armed r.old table q due ∧
      r.reg.timer.Due due ∧ r.reg.timer.ActivationValid c.value.toNat := by
  obtain ⟨tr,v,run,n,grant,held,owns,_,time,valid,route,err⟩ :=
    through_poll e.entry e.targets mode r.old r.abi.poll r.valid e.loc e.fresh e.owner r.result r.receipt r.output
  obtain ⟨site,zero⟩ := route
  obtain ⟨size,live⟩ := e.capacity
  exact ⟨tr,v,size,run,n,grant,site,held,run.retry,pair_bounds e.entry.start.layout e.fresh e.owner live,
    err,zero,owns,time,valid⟩

def NoBuffer (s : Cpu) (exports : String → Val) (p : ProcessView) (api : Val)
    (r : Fallback c due q) (err : UInt32) (tr : Trace) (v : Cpu) :=
  ∃ front tail w, tr.timed = front ++ tail ∧ RetryRun s exports p api r {tr with timed := front} w ∧
    NoSet s w exports p r.old q (socketWord s) err r.choice r.abi.lookup r.abi.release tail v

theorem no_buffer (e : RetryLoans s exports process api rights req table q)
    (mode : waitPlan s c = .timer due) (r : Fallback c due q)
    (err : UInt32) (positive : validError .macos err) (owners : Val → Option Nat) :
    ∃ tr v, NoBuffer s exports process api r err tr v ∧ tr.length ≤ 140 ∧
      ClockGranted s api rights tr.clock ∧ Restored s v ∧ EventImage s v (nativeIdle err) ∧
      Completion req (waitPlan s c) c.value.toNat (nativeIdle err) ∧ nativeIdle err ≠ .idle 0 ∧
      Armed r.old table q due ∧ r.reg.timer.Due due ∧ r.reg.timer.ActivationValid c.value.toNat ∧
      Lifetime.Restores (Lifetime.installed table owners r.old q) table owners r.old q req.socket := by
  obtain ⟨front,w,sz,run,n,grant,point,held,fd,b,_,zero,owns,time,valid⟩ := retry e mode r
  obtain ⟨tail,v,body,k,restored,image⟩ :=
    no_set e.entry e.set point held fd b zero err r.choice r.abi.lookup r.abi.release
  refine ⟨{front with timed := front.timed ++ tail},v,⟨front.timed,tail,w,rfl,run,body⟩,?_,
    grant,restored,image,.selectAllocationError due mode err positive,native_idle_nonzero _ positive,
    owns,time,valid,Lifetime.no_buffer r.old owners e.fresh e.owner⟩
  simp only [Trace.length,List.length_append] at *
  omega

end Timer

end Discv5.ShellReceive.MacOS.X86_64
