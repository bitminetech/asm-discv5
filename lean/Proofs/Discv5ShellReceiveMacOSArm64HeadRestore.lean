import Proofs.Discv5ShellReceiveMacOSArm64HeadByte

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

def HeadPerm (s t : State) (p : ProcessView) := ∀ i < 8,
  t.mem.rawPerm (p.thread+8+BitVec.ofNat 64 i) = s.mem.rawPerm (p.thread+8+BitVec.ofNat 64 i)

theorem raw_linked (c : Context) (m : Memory) (a : Address) (h : m.canRead a 1 = true) :
    (linkedMemory c m).rawPerm a = m.rawPerm a := by
  unfold linkedMemory linkMemory
  dsimp only
  repeat' first
    | exact h
    | rfl
    | apply Access.read_after_store
    | refine (raw_quad ?_ _ _).trans ?_

theorem ThroughPoll.raw {reg : Registration samples.origin due} {result : RegisterOutput reg}
    {wait : ABICompletion} {p : PairPollResult due samples.origin} {reply : PairOutput p} {tr : Trace}
    (run : ThroughPoll s api exports process samples due old abi r reg result wait p reply tr t)
    (layout : HeadLayout s exports process q) : HeadPerm s t process := by
  obtain ⟨_,_,u,v,_,_,registration,_,_,_,delta⟩ := run.run
  obtain ⟨_,_,_,setup,_⟩ := registration.setup
  have start := wait_changes process setup.entry.atWait
  have after := stored_changes (context s exports process) u old r
  intro i hi
  have read := canRead_slice _ _ i 1 8 (by omega) layout.area.readable
  have clean := layout.area.separate i hi
  refine Eq.trans (same_raw (delta.cells _ (fun x => clean (working_local x)))) ?_
  rw [setup.callable.memory]
  refine (raw_linked _ _ _ (after.readable _ _ (start.readable _ _ read))).trans ?_
  exact same_raw ((after.cells _ clean).trans (start.cells _ (layout.away i hi)))

theorem released_effect (layout : HeadLayout s exports process q) (before : TimerMemory s t process)
    (raw : HeadPerm s t process) (close : Cleanup.CloseResult)
    (mem : u.mem = released (context s exports process) t.mem close)
    (restored : u.mem.read64 (process.thread+8) = q.previousHandler.toBitVec) :
    Changes (mutableByte s process) s.mem u.mem := by
  let c := context s exports process
  have effect : Changes (during s process) s.mem u.mem := by
    rw [mem]
    have pop := quad before.effect (t.mem.read64 (c.sp+248)) (p := process.thread+8)
      (fun i hi => .inr ⟨i,hi,rfl⟩)
    exact pop.word close.errno (a := process.errnoAddress) (fun i hi => .inl (.inr (.inr (.inl ⟨i,hi,rfl⟩))))
  refine ⟨?_,effect.readable,effect.perms⟩
  intro a outside
  by_cases inHead : Within (process.thread+8) 8 a
  · obtain ⟨i,hi,rfl⟩ := inHead
    have read := canRead_slice _ _ i 1 8 (by omega) layout.area.readable
    refine equal_cells read (effect.readable _ _ read) ?_ ?_
    · have apart : Apart (process.thread+8+BitVec.ofNat 64 i) process.errnoAddress 4 :=
        fun j hj eq => layout.area.separate i hi (.inr ⟨j,hj,eq.symm⟩)
      rw [mem,released]
      refine (same_raw (word_outside _ _ apart)).trans ?_
      exact (raw_quad (before.effect.readable _ _ read) _ _).trans (raw i hi)
    · rw [← link_byte _ _ _ hi,← link_byte s.mem _ _ hi,restored,layout.previous]
  · exact effect.cells a (fun allowed => allowed.elim outside inHead)

end Timer

end Discv5.ShellReceive.MacOS.ARM64
