import Proofs.Discv5ShellReceiveMacOSArm64Callable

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

open Discv5.ShellReceive.MacOSQueue (Fresh reserve reserve_preserves_socket)
open Discv5.ShellReceive (DescriptorTable Owns Socket)
open Now (savedBase)

variable {api : Address} {exports : String → Address} {process : ProcessView}
    {samples : ClockSamples} {due : Nat}

structure HeadLayout (s : State) (exports : String → Address) (process : ProcessView) (q : Queue) : Prop where
  area : ThreadArea (context s exports process) s.mem
  away : ∀ i < 8, ¬mutableByte s process (process.thread+8+BitVec.ofNat 64 i)
  previous : s.mem.read64 (process.thread+8) = q.previousHandler.toBitVec
  handler : atOffset (savedBase s) 232 = q.handler.toBitVec

theorem HeadLayout.keep {q : Queue} (layout : HeadLayout s exports process q)
    (h : AtWait s u samples) :
    ThreadArea (context s exports process) u.mem ∧
    u.mem.read64 (process.thread+8) = q.previousHandler.toBitVec := by
  have changes := wait_changes process h
  exact ⟨⟨layout.area.space,changes.readable _ _ layout.area.readable,
    (changes.writable _ _).trans layout.area.writable,layout.area.separate⟩,
    (same_word fun i hi => changes.cells _ (layout.away i hi)).trans layout.previous⟩

structure Setup (s : State) (api : Address) (exports : String → Address) (process : ProcessView)
    (samples : ClockSamples) (due : Nat) (old : CancelState) (abi : SetupABI) (r : QueueOutput)
    (tr : Trace) (u t : State) : Prop where
  start : StartRun s api exports samples tr.start u
  entry : Entry s u exports process samples due
  timed : SetupRun (context s exports process) u old abi r tr.timed t
  callable : Callable (context s exports process) u t old r

theorem to_timer (e : TimerLoans s api exports process) (armed : samples.wait s = .timer due)
    {q : Queue} {table : DescriptorTable} {socket : Socket} (layout : HeadLayout s exports process q)
    (fresh : Fresh table q) (owner : Owns table socket) (old : CancelState)
    (abi : SetupABI) (r : QueueOutput) (opened : r.opened q) :
    ∃ trace u t, Setup s api exports process samples due old abi r trace u t ∧
      trace.length ≤ 97 ∧ SavedFrame (Now.childState s) t ∧
      t.pc = sitePC s.pc 60 ∧ (t.readReg64 (.gpr 24)).toNat = due ∧
      t.mem.read32 (savedBase s + 208) = q.fd.toBitVec.truncate 32 ∧
      t.mem.read64 (process.thread+8) = q.handler.toBitVec ∧
      LinkedHandler (savedBase s) process.thread (LocalCall.target s.pc .cleanup)
        q.previousHandler.toBitVec t.mem ∧
      OwnsQueue old table q ∧ Owns (reserve table q) socket := by
  obtain ⟨front,v,start,k,entry⟩ := timer_start e armed
  obtain ⟨area,oldHead⟩ := layout.keep entry.atWait
  have frame := ((wait_changes process entry.atWait).writable _ _).trans e.wait.frame
  obtain ⟨tail,w,run,n,state⟩ := setup e.area entry.active entry.site entry.read frame area old abi r opened
  refine ⟨⟨front,tail⟩,v,w,⟨start,entry,run,state⟩,?_,saved_trans entry.atWait.saved state.saved,
    state.pc,?_,?_,state.linked.head.trans layout.handler,?_,owns_queue old fresh,
    reserve_preserves_socket table q socket fresh owner⟩
  · dsimp only [Trace.length]; omega
  · rw [state.tick]; exact entry.tick
  · refine state.descriptor.trans ?_
    rw [← opened.1]
    simp [pollWord,BitVec.zeroExtend,BitVec.truncate,BitVec.setWidth_setWidth_of_le]
  · rw [← oldHead]; exact state.linked

end Timer

end Discv5.ShellReceive.MacOS.ARM64
