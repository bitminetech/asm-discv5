import Proofs.Discv5ShellReceiveMacOSX86HeapIdleStage
import Proofs.Discv5ShellReceiveMacOSX86ErrorExitStage
import Proofs.Discv5ShellReceiveMacOSX86SelectIdle

namespace Discv5.ShellReceive.MacOS.X86_64

variable {watch : BitVec 64 → Prop}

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

variable {fd : Val} {bytes : Nat → BitVec 8}

variable {result : SelectCompletion due origin} {fdReady timerReady : Bool}

variable {owners : Val → Option Nat}


variable {l : Loader}

noncomputable def Loader.afterSelectedIdle (l : Loader) (s : Cpu) (exports : String → Val) (reg : SelectCompletion due origin) :=
  match reg with
  | .error .. => (l.advance s exports Site.timerErrno.image).heapReleased s exports
  | _ => l.heapReleased s exports

def selectedIdleChecks (s : Cpu) (p : ProcessView) (old : CancelState) (q : Queue) (reg : SelectCompletion due origin)
    (ptr : Val) (free : Cleanup.FreeABI) (get : NativeVolatile) (abi : ReleaseABI) :=
  match reg with
  | .error .. => lookupCheck s p 590 get :: heapReleaseChecks s p old q ptr free abi
  | _ => heapReleaseChecks s p old q ptr free abi

theorem idle_selected_stage (e : RetryLoans s exports process api rights req table q)
    (a : Allocation s process q owners) (held : Held s process old q a.ptr u.mem)
    (clear : u.regs.r13 = 0) (finish : SelectIdleResult result event)
    (dest : SelectRoute s exports process u result) (get : NativeVolatile) (abi : ReleaseABI)
    (current : LoadedAt s u exports l) (area : LoadArea watch s process)
    (handler : HandlerArea watch s process) (room : NestedArea s) (output : IdleArea watch s) :
    ∃ tr v, SelectIdle s u exports process old q a get abi tr v ∧ tr.length ≤ 42 ∧
      Restored s v ∧ EventImage s v event ∧ Stage watch s exports u v l (l.afterSelectedIdle s exports result) 67
        (selectedIdleChecks s process old q result a.ptr a.free get abi) := by
  cases finish with
  | error err valid =>
    obtain ⟨site,empty,read⟩ := dest
    obtain ⟨front,w,call,k,point,mem,value,ready,first⟩ :=
      lookup_stage site e.entry.layout e.entry.start.setup.receive Site.timerErrno 114
        (by decide +kernel) (by decide +kernel) err read get current area
    have keep : Held s process old q a.ptr w.mem := by
      rw [mem];exact held.keep ((QueueFrame.refl _ _ _).push e.entry.layout 590)
    obtain ⟨tail,v,last,n,back,image,path⟩ := heap_idle_stage e.entry e.set.toCleanupTargets a.scratch
      a.space.nonnull a.free point keep abi (ready.trans empty) err value first.loaded area handler room output
    exact ⟨_,v,.syscall call last,by simp [k,n],back,image,first.append path⟩
  | elapsed =>
    obtain ⟨site,empty⟩ := dest
    obtain ⟨tr,v,last,n,back,image,path⟩ := heap_idle_stage e.entry e.set.toCleanupTargets a.scratch
      a.space.nonnull a.free site held abi empty 0 clear current area handler room output
    exact ⟨tr,v,.direct last,by omega,back,image,path.widen (by decide)⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
