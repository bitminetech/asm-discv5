import Proofs.Discv5ShellReceiveMacOSArm64SetupStage

namespace Discv5.ShellReceive.MacOS.ARM64

variable {watch : BitVec 64 → Prop}

open Arm64 Discv5.Baseline
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellSockaddr.ARM64 (observe Observation)

set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)
open Discv5.ShellReceive (ReceiveRequest)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState)

open Discv5.ShellReceive.MacOS.X86_64 (PairPollResult)
open Now (savedBase)

open Discv5.ShellNow.ARM64.System (sitePC)

namespace Timer

variable {c : Context} {s t : State} {n : Nat} {op : NativeService} {site : Service.Site n op}
    {arg : Request} {abi : ABICompletion} {r : ServiceReturn} {tr : List Observation} {l : Loader}

def StackRun (c : Context) (s t : State) (n : Nat) :=
  ∃ path, path.length = n ∧ Segment c.base c.stop s path t ∧
    ∀ a, Apart a c.sp 272 → ∀ o ∈ path, DataApart a o

theorem StackRun.append {u : State} {m : Nat} (x : StackRun c s t n) (y : StackRun c t u m) :
    StackRun c s u (n+m) := by
  obtain ⟨xs,hx,p,h⟩ := x
  obtain ⟨ys,hy,q,k⟩ := y
  exact ⟨_,by rw [List.length_append,hx,hy],p.append q,fun a f o mem =>
    (List.mem_append.mp mem).elim (h a f o) (k a f o)⟩

theorem StackRun.stage (h : StackRun c s t n) (current : LoadedAt c s l) (area : LoadArea watch c)
    (delta : Changes (localWrite c) s.mem t.mem) : Stage watch c s t l l n [] := by
  obtain ⟨xs,len,run,ok⟩ := h
  have result := Stage.segment run current (current.frame area delta) area
    (fun a m => ok a (area.data _ m).1)
  rwa [len] at result

theorem StackRun.block {start count : Nat} {states : Nat → State} {ins : Fin count → Instr}
    (block : Block c.base start count states ins) (outside : ∀ i : Slot, sitePC c.base i.val ≠ c.stop)
    (away : ∀ a, Apart a c.sp 272 → ∀ i : Fin count, DataApart a (observe (ins i) (states i.val))) :
    StackRun c (states 0) (states count) count := by
  obtain ⟨xs,len,run,_,_,ok⟩ := block.accesses outside
    (fun o => ∀ a, Apart a c.sp 272 → DataApart a o)
    (fun i a m => away a m i) count (Nat.le_refl _)
  exact ⟨xs,len,run,fun a f o m => ok o m a f⟩

theorem StackRun.dest {u : State} (h : StackRun c s t n) (path : Segment c.base c.stop s tr u)
    (len : tr.length = n) : t = u := by
  obtain ⟨_,h₁,run,_⟩ := h
  exact (Retired.same_length (step := LinkedStep c.base c.stop) linked_unique run.block path.block
    (h₁.trans len.symm)).2

end Timer

end Discv5.ShellReceive.MacOS.ARM64
