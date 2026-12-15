import Proofs.Discv5ShellReceiveMacOSArm64HeapIdle

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.ShellReceive.MacOSQueue (CancelState)

namespace Timer

variable {c : Context} {s t u : State}

open Discv5.ShellReceive.MacOSQueue (Queue)
open Discv5.Bucket.ARM64 (read64_write64 read64_write64_disjoint write64_outside)

open Discv5.ShellReceive.MacOS.X86_64 (PairPollResult readyDescriptorCount)
variable {origin due : Nat}

open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns)
open Discv5.ShellReceive.MacOSQueue (Ownership Fresh reserve)
open Discv5.ENREndpoint.ARM64 (canRead_slice)
open Now (savedBase ReturnedFrame)
variable {api : Address} {exports : String → Address} {process : ProcessView}
    {samples : ClockSamples} {old : CancelState} {abi : TimerABI}
    {r : QueueOutput} {q : Queue} {req : ReceiveRequest}

variable {p : Address} {x y : BitVec 32} {m n : Memory}

open Cleanup (FreeClose FreeABI Scratch CloseResult closeWrites)


def readFD (req : ReceiveRequest) := req.socket.descriptor.toUInt32.toBitVec
def timerFD (q : Queue) := q.fd.toBitVec.truncate 32

structure Fallback (samples : ClockSamples) (due : Nat) (q : Queue) where
  old : CancelState
  abi : TimerABI
  opened : QueueOutput
  valid : opened.opened q
  reg : Registration samples.origin due
  result : RegisterOutput reg
  receipt : reg.copyout = some (registrationReceipt 0)
  wait : ABICompletion
  flags : BitVec 16
  nonzero : flags ≠ 0
  unreliable : flags ≠ 1
  output : PairOutput (PairPollResult.unreliableQueue (due := due) (origin := samples.origin)
    flags nonzero unreliable)
  choice : SelectABI
  free : FreeABI

structure SelectLoans (s : State) (api : Address) (exports : String → Address) (process : ProcessView)
    (req : ReceiveRequest) (table : DescriptorTable) (q : Queue) (p : Address) : Prop where
  entry : TimerLoans s api exports process
  frame : s.mem.canRead (savedBase s) 272 = true
  buffers : Buffers s process req
  apart : SocketApart s process
  layout : HeadLayout s exports process q
  fresh : Fresh table q
  owner : Owns table req.socket
  capacity : ∃ size, LiveTable (reserve table q) size
  allocation : SetSpace (context s exports process) s.mem p (readFD req) (timerFD q)
  scratch : Scratch (context s exports process) s.mem (savedBase s)

variable {table : DescriptorTable}

def ThroughSelect (s : State) (api : Address) (exports : String → Address)
    (process : ProcessView) (req : ReceiveRequest) (p : Address)
    (f : Fallback samples due q) (r : SelectCompletion due samples.origin) (out : SelectOutput r)
    (trace : Trace) (t : State) :=
  ∃ front tail v, trace.timed = front ++ tail ∧
    ThroughPoll s api exports process samples due f.old f.abi f.opened f.reg f.result f.wait
      (.unreliableQueue f.flags f.nonzero f.unreliable) f.output ⟨trace.start,front⟩ v ∧
    SelectRun (context s exports process) v f.old f.choice p (readFD req) (timerFD q) r out tail t ∧
    TimerMemory s v process ∧ AfterSelect (context s exports process) v t p (readFD req) (timerFD q)

theorem through_select (e : SelectLoans s api exports process req table q p)
    (armed : samples.wait s = .timer due) (f : Fallback samples due q)
    (r : SelectCompletion due samples.origin) (out : SelectOutput r) :
    ∃ tr t, ThroughSelect s api exports process req p f r out tr t ∧ tr.length ≤ 195 ∧
      SavedFrame (Now.childState s) t ∧ Active (context s exports process) t ∧
      HeapSpace (context s exports process) t.mem f.old q p ∧
      SelectRoute (context s exports process) t r ∧ t.readReg64 (.gpr 23) = 0 ∧
      Armed f.old table q due ∧ Owns (reserve table q) req.socket := by
  obtain ⟨start,v,run,n,saved,active,grant,memory,route,clear,resource,retained,_⟩ :=
    through_poll e.entry armed table e.layout e.frame e.buffers e.apart e.fresh e.owner f.old f.abi
      f.opened f.valid f.reg f.result f.receipt f.wait
      (.unreliableQueue f.flags f.nonzero f.unreliable) f.output
  obtain ⟨size,live⟩ := e.capacity
  have bounds := pair_bounds e.fresh e.owner live
  have read := memory.effect.readable _ _ (canRead_slice _ _ 200 4 _ (by decide) e.frame)
  have write := (memory.effect.writable _ _).trans e.entry.wait.frame
  have area := e.allocation.keep memory.effect
  obtain ⟨tail,t,path,k,post,dest⟩ := select_run e.entry.area ⟨active,route.1,write⟩ area
    (run.socket_fd e.buffers) grant.fd read grant route.2 bounds f.choice r out
  have space := post.heap e.entry.area area grant (e.scratch.keep memory.effect) write
  refine ⟨⟨start.start,start.timed ++ tail⟩,t,⟨start.timed,tail,v,rfl,run,path,memory,post⟩,
    ?_,saved_trans saved post.saved,post.live,space,dest,post.err.trans clear,resource,retained⟩
  simp only [Trace.length,List.length_append] at *
  omega

end Timer

end Discv5.ShellReceive.MacOS.ARM64
