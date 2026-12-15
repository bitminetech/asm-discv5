import Proofs.Discv5ShellReceiveMacOSX86WalkTimer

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

variable {due origin : Nat} {reg : Registration origin due} {poll : PairPollResult due origin}
    {result : SelectCompletion due origin} {owners : Val → Option Nat}

theorem FailedQueue.walk {s u : Cpu} {exports : String → Val} {p : ProcessView}
    {old : CancelState} {abi : FailureABI} {tr : List Access} {t : Cpu}
    (h : FailedQueue s u exports p old abi tr t) :
    Walk s.rip (continuation s) exports u tr t := by
  obtain ⟨_,_,_,_,_,_,_,_,_,eq,a,b,d,e,f⟩ := h
  rw [eq]
  exact (((a.walk.append b.walk).append d.walk).append e.walk).append f.walk

theorem DropDisabled.walk {s u : Cpu} {exports : String → Val} {p : ProcessView} {old : CancelState}
    {q : Queue} {get : NativeVolatile} {abi : ReleaseABI} {tr : List Access} {v : Cpu}
    (h : DropDisabled s u exports p old q get abi tr v) :
    Walk s.rip (continuation s) exports u tr v := by
  obtain ⟨_,_,_,_,_,_,_,eq,a,b,d,_,e⟩ := h
  rw [eq]
  exact ((a.walk.append b.walk).append d.walk).append e.walk

theorem SelectEnter.walk {s u : Cpu} {exports : String → Val} {p : ProcessView} {old : CancelState}
    {guard : NativeVolatile} {tr : List Access} {v : Cpu}
    (h : SelectEnter s u exports p old guard tr v) :
    Walk s.rip (continuation s) exports u tr v := by
  obtain ⟨_,_,_,eq,a,b⟩ := h
  rw [eq]
  exact a.walk.append b.walk

theorem AllocateRun.walk {s u : Cpu} {exports : String → Val} {process : ProcessView} {old : CancelState}
    {x y : Val} {abi : SetABI} {reply : Return} {tr : List Access} {v : Cpu}
    (h : AllocateRun s u exports process old x y abi reply tr v) :
    Walk s.rip (continuation s) exports u tr v := by
  obtain ⟨_,_,_,_,_,eq,a,b,d⟩ := h
  rw [eq]
  exact (a.walk.append b.walk).append d.walk

theorem NoSet.walk {s u : Cpu} {exports : String → Val} {p : ProcessView} {old : CancelState} {q : Queue}
    {x : Val} {err : UInt32} {choice : SetABI} {get : NativeVolatile} {abi : ReleaseABI}
    {tr : List Access} {v : Cpu}
    (h : NoSet s u exports p old q x err choice get abi tr v) :
    Walk s.rip (continuation s) exports u tr v := by
  obtain ⟨_,_,_,eq,a,b⟩ := h
  rw [eq]
  exact a.walk.append b.walk

theorem SetRun.walk {s u : Cpu} {exports : String → Val} {process : ProcessView} {old : CancelState}
    {q : Queue} {p x : Val} {abi : SetABI} {tr : List Access} {v : Cpu}
    (h : SetRun s u exports process old q p x abi tr v) :
    Walk s.rip (continuation s) exports u tr v := by
  obtain ⟨_,_,_,eq,a,b⟩ := h
  rw [eq]
  exact a.walk.append b.walk

theorem ToSelect.walk {s u : Cpu} {exports : String → Val} {process : ProcessView} {old : CancelState}
    {q : Queue} {p x : Val} {abi : SetABI} {enable : NativeVolatile} {tr : List Access} {v : Cpu}
    (h : ToSelect s u exports process old q p x abi enable tr v) :
    Walk s.rip (continuation s) exports u tr v := by
  obtain ⟨_,_,_,_,_,eq,a,b,d⟩ := h
  rw [eq]
  exact (a.walk.append b.walk).append d.walk

theorem SelectRun.walk {s u : Cpu} {exports : String → Val} {process : ProcessView} {old : CancelState}
    {q : Queue} {p x : Val} {choice : SetABI} {abi : SelectABI} {out : SelectOutput result}
    {tr : List Access} {v : Cpu}
    (h : SelectRun s u exports process old q p x choice abi out tr v) :
    Walk s.rip (continuation s) exports u tr v := by
  obtain ⟨_,_,_,_,_,eq,a,_,b,d⟩ := h
  rw [eq]
  exact (a.walk.append b.walk).append d.walk

variable {s u v : Cpu} {exports : String → Val} {process : ProcessView}
    {old : CancelState} {q : Queue} {abi : ReleaseABI} {lookup : NativeVolatile}
    {tr : List Access} {a : Allocation s process q owners}

theorem IdleExit.walk (h : IdleExit s u exports process old q lookup abi tr v) :
    Walk s.rip (continuation s) exports u tr v := by
  cases h with
  | syscall read last => exact read.walk.append last.walk
  | direct last => exact last.walk

theorem SelectIdle.walk (h : SelectIdle s u exports process old q a lookup abi tr v) :
    Walk s.rip (continuation s) exports u tr v := by
  cases h with
  | syscall read last => exact read.walk.append last.walk
  | direct last => exact last.walk

end Timer

end Discv5.ShellReceive.MacOS.X86_64
