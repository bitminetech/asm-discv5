import Proofs.Discv5ShellReceiveMacOSArm64SelectFrame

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


open Now (stackBase)
variable {table : DescriptorTable} {f : Fallback samples due q}
    {completion : SelectCompletion due samples.origin} {out : SelectOutput completion} {tr : Trace}

open Discv5.ShellReceive (received)

def HeapToDatagram (c : Context) (s : State) (old : CancelState) (q : Queue) (p : Address)
    (free : FreeABI) (abi : ReleaseABI) (tr : List Observation) (t : State) :=
  ∃ front v, tr = front ++ [observe afterRestore v] ∧ HeapRelease c s old q p free abi front v ∧
    Segment c.base c.stop v [observe afterRestore v] t

theorem heap_ready (e : SelectLoans s api exports process req table q p)
    (run : ThroughSelect s api exports process req p f completion out tr t)
    (h : Active (context s exports process) t) (pc : t.pc = sitePC s.pc 147)
    (space : HeapSpace (context s exports process) t.mem f.old q p)
    (ready : t.readReg32 (.gpr 22) = 1) :
    ∃ path z, HeapToDatagram (context s exports process) t f.old q p f.free f.abi.release path z ∧
      path.length = 33 ∧ SavedFrame t z ∧
      ReadyFrameFor s z exports process (heapWrites s process p (readFD req) (timerFD q)) := by
  obtain ⟨front,v,body,k,act,site,saved,args,count,_,change⟩ :=
    heap_release e.entry.area h pc space f.free f.abi.release
  have low : v.readReg .W32 (.gpr 22) ≠ 0 := by
    change ((v.readReg64 (.gpr 22)).truncate 32).zeroExtend 64 ≠ _
    rw [count,show (t.readReg64 (.gpr 22)).truncate 32 = 1 from ready];decide
  have jump := branch act site
  dsimp only at jump
  rw [if_neg low] at jump
  let z := v.setPC (sitePC s.pc 180)
  have g : Frame v z := ⟨rfl,Kept.of_regs rfl,rfl⟩
  have a := act.keep g act.live
  have effects := run.released e space (u := v) change
  obtain ⟨_,_,_,_,_,_,before,after⟩ := run
  refine ⟨_,z,⟨front,v,rfl,body,jump⟩,by simp [k],saved_trans saved g.saved,
    effects,a.stack,args.socket.trans (after.kept.socket.trans before.socket),a.event,?_,a.live,rfl,a.aligned⟩
  rw [a.stack,a.event]; exact a.loans

structure SetSeparate (s : State) (p : Address) (req : ReceiveRequest) (q : Queue) : Prop where
  context : ∀ i < 8, ¬Within p (bitmapBytes (readFD req) (timerFD q))
    (s.readReg64 .x0 + BitVec.ofNat 64 i)
  endpoint : ∀ a, Within (LocalCall.endpoint.target s.pc) 136 a →
    ¬Within p (bitmapBytes (readFD req) (timerFD q)) a

theorem selected_datagram (e : SelectLoans s api exports process req table q p)
    (ep : EndpointLayout s process) (sep : SetSeparate s p req q)
    (frame : ReadyFrameFor s t exports process (heapWrites s process p (readFD req) (timerFD q)))
    (receive lookup : ABICompletion) (reply : NativeReceive req) (copy : NativeCopy reply) :
    ∃ path v, DatagramReplay s.pc (s.readReg64 .lr) t exports process receive lookup reply path v ∧
      path.length ≤ 90 ∧ Reloaded t v ∧
      EventImage v.mem (s.readReg64 .x2) (received .macos req reply.reply) := by
  have grants := ready_grants_for e.entry.wait e.buffers ep frame (fun _ => Or.inl)
    (fun i hi hit => hit.elim (e.buffers.context i hi) (sep.context i hi))
    (fun a ha hit => hit.elim (ep.stable a ha) (sep.endpoint a ha)) receive reply (sender_copy _ _ copy)
  obtain ⟨path,v,run,k,reloaded,image⟩ :=
    datagram_replay grants.entry receive lookup reply grants.sender grants.endpoint
  rw [frame.event] at image
  exact ⟨path,v,run,k,reloaded,image⟩

end Timer

end Discv5.ShellReceive.MacOS.ARM64
