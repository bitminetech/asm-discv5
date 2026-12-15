import Proofs.Discv5ShellReceiveMacOSArm64ReceiptVisit
import Proofs.Discv5ShellReceiveMacOSCertified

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

abbrev Contract := State → Action → Prop

def expects (op : NativeService) (arg : Request) (stack link : Address)
    (abi : ABICompletion) (effect : State → ServiceReturn → Prop) : Contract :=
  fun dest action => request op dest = arg ∧
    ∃ reply, action = .native op arg stack link abi reply ∧ effect dest reply

structure Stage (watch : Address → Prop) (c : Context) (start finish : State) (l k : Loader)
    (bound : Nat) (checks : List Contract) : Prop where
  binder : k.binder = l.binder
  loaded : LoadedAt c finish k
  path : ∃ xs es, xs.length ≤ bound ∧
    Guarded (SafeAccess watch) (SafeBoundary watch c.base)
        (LinkedStep c.base c.stop) (Perform c.base c.exports)
      (Binding.ResolveEvent c.base l.binder c.exports) (changeBytes l.writes start) xs es
        (changeBytes k.writes finish) checks

variable {k m : Loader} {b d : Nat} {f g : List Contract} {w : State}

theorem Stage.append (first : Stage watch c s t l k b f)
    (second : Stage watch c t w k m d g) :
    Stage watch c s w l m (b+d) (f ++ g) := by
  obtain ⟨xs,es,bx,h⟩ := first.path
  obtain ⟨ys,fs,by',r⟩ := second.path
  rw [first.binder] at r
  exact ⟨second.binder.trans first.binder,second.loaded,_,_,by rw [List.length_append]; omega,
    .join h r⟩

theorem Stage.run (h : Stage watch c s t l k b f) :
    ∃ xs es, xs.length ≤ b ∧
      Binding.Run c.base c.stop l.binder c.exports (changeBytes l.writes s) xs es
        (changeBytes k.writes t) := by
  obtain ⟨xs,es,n,path⟩ := h.path
  exact ⟨xs,es,n,path.run⟩

theorem Visit.stage {effect : State → ServiceReturn → Prop}
    (h : Visit watch c site s arg abi r t l effect) :
    Stage watch c s t l (l.advance c site.image) 12
      [expects op arg c.sp (sitePC c.base (n+1)) abi effect] := by
  obtain ⟨after,_,path,dest,len,front,_,args,output,run,safe,events⟩ := h
  refine ⟨rfl,after,path,_,?_,⟨.call ?_ front ⟨args,_,rfl,output⟩ run,safe,events⟩⟩
  · rw [len]; split <;> decide
  · unfold Loader.events Binding.events
    split
    · exact .inr ⟨_,rfl⟩
    · exact .inl rfl

end Timer

end Discv5.ShellReceive.MacOS.ARM64
