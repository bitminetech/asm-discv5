import Proofs.Discv5ShellReceiveMacOSArm64PairRun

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

def during (s : State) (p : ProcessView) (a : Address) : Prop :=
  mutableByte s p a ∨ Within (p.thread+8) 8 a

theorem local_during (a : Address) (w : localWrite (context s exports process) a) :
    during s process a :=
  Or.inl (w.elim Or.inl (fun err => .inr (.inr (.inl err))))

theorem install_effect (s : State) (exports : String → Address) (p : ProcessView) (m : Memory) :
    Changes (during s p) m (linkedMemory (context s exports p) m) := by
  have stack : Changes.Allows (during s p) (savedBase s) 272 :=
    fun i hi => .inl (stack_allowed s p i hi)
  have h := quad (Changes.refl (during s p) m) p.thread (stack.part 256 8 (by decide))
  have b := quad h 0 (stack.part 264 8 (by decide))
  have cb := quad b (LocalCall.target s.pc .cleanup) (stack.part 232 8 (by decide))
  have arg := quad cb (atOffset (savedBase s) 208) (stack.part 240 8 (by decide))
  have prior := quad arg (m.read64 (p.thread+8)) (stack.part 248 8 (by decide))
  exact quad prior (atOffset (savedBase s) 232) (p := p.thread+8) (fun i hi => .inr ⟨i,hi,rfl⟩)

theorem Setup.effects {tr : Trace} {setup : SetupABI}
    (h : Setup s api exports process samples due old setup r tr u t) :
    Changes (during s process) s.mem t.mem := by
  rw [h.callable.memory]
  have start := weaken (wait_changes process h.entry.atWait) (q := during s process) (fun _ => Or.inl)
  have opened := weaken (stored_changes (context s exports process) u old r) local_during
  exact (start.trans opened).trans (install_effect s exports process _)

structure TimerMemory (s t : State) (process : ProcessView) : Prop where
  effect : Changes (during s process) s.mem t.mem
  socket : t.readReg64 (.gpr 19) = s.readReg64 .x0

theorem TimerMemory.use {v : State} (h : TimerMemory s t process) (k : Kept t v)
    (delta : Changes (working (context s exports process)) t.mem v.mem) :
    TimerMemory s v process :=
  ⟨h.effect.trans (weaken delta (fun a z => local_during a (working_local z))),k.socket.trans h.socket⟩

theorem TimerMemory.socket_read (h : TimerMemory s t process) (e : TimerLoans s api exports process) :
    t.mem.canRead (t.readReg64 (.gpr 19)) 8 = true := by
  rw [h.socket]; exact h.effect.readable _ _ e.wait.socket

def SocketApart (s : State) (p : ProcessView) :=
  ∀ i < 8, Apart (s.readReg64 .x0 + BitVec.ofNat 64 i) (p.thread+8) 8

theorem TimerMemory.socket_word (h : TimerMemory s t process) (b : Buffers s process req)
    (apart : SocketApart s process) : pollSocket t = s.mem.read64 (s.readReg64 .x0) := by
  unfold pollSocket
  rw [h.socket]
  apply same_word
  intro i hi
  apply h.effect.cells
  rintro (modifies | ⟨j,hj,eq⟩)
  · exact b.context i hi modifies
  · exact apart i hi j hj eq.symm

end Timer

end Discv5.ShellReceive.MacOS.ARM64
