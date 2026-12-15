import Proofs.Discv5ShellReceiveMacOSX86ReceiptVisit
import Proofs.Discv5ShellReceiveMacOSCertified

namespace Discv5.ShellReceive.MacOS.X86_64

variable {watch : BitVec 64 → Prop}

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {s t u v : Cpu} {api base stop : Val} {c : ClockReply} {exports : String → Val}
    {xs ys : List Access} {actions : List Action}

open Discv5.ShellReceive.MacOS.Imports

namespace Timer

variable {pc : Nat} {op : Service} {site : Site pc op} {arg : NativeRequest}
    {abi : NativeVolatile} {r : Return} {l : Loader} {p : ProcessView}

abbrev Contract := Cpu → Action → Prop

def expects (op : Service) (arg : NativeRequest) (stack link : Val)
    (abi : NativeVolatile) (effect : Cpu → Return → Prop) : Contract :=
  fun dest action => request op dest = arg ∧
    ∃ reply, action = .native op arg stack link abi reply ∧ effect dest reply

structure Stage (watch : Val → Prop) (s : Cpu) (exports : String → Val) (start finish : Cpu) (l k : Loader)
    (bound : Nat) (checks : List Contract) : Prop where
  binder : k.binder = l.binder
  loaded : LoadedAt s finish exports k
  path : ∃ xs es, xs.length ≤ bound ∧
    Guarded (SafeAccess watch) (SafeBoundary watch s.rip)
        (LinkedStep s.rip (continuation s)) (Perform s.rip exports)
      (Binding.ResolveEvent s.rip l.binder exports) (changeBytes l.writes start) xs es
        (changeBytes k.writes finish) checks

variable {k m : Loader} {b d : Nat} {f g : List Contract} {w : Cpu}

theorem Stage.append (first : Stage watch s exports u v l k b f)
    (second : Stage watch s exports v w k m d g) :
    Stage watch s exports u w l m (b+d) (f ++ g) := by
  obtain ⟨xs,es,bx,h⟩ := first.path
  obtain ⟨ys,fs,by',r⟩ := second.path
  rw [first.binder] at r
  exact ⟨second.binder.trans first.binder,second.loaded,_,_,by rw [List.length_append]; omega,
    .join h r⟩

theorem Stage.run (h : Stage watch s exports u v l k b f) :
    ∃ xs es, xs.length ≤ b ∧
      Binding.Run s.rip (continuation s) l.binder exports (changeBytes l.writes u) xs es
        (changeBytes k.writes v) := by
  obtain ⟨xs,es,n,path⟩ := h.path
  exact ⟨xs,es,n,path.run⟩

theorem Visit.stage {effect : Cpu → Return → Prop}
    (h : Visit watch s u exports site arg abi r v l effect) :
    Stage watch s exports u v l (l.advance s exports site.image) 7
      [expects op arg (sp s-8) (s.rip+BitVec.ofNat 64 (pc+5)) abi effect] := by
  obtain ⟨after,_,path,dest,len,front,_,args,output,run,safe,events⟩ := h
  refine ⟨rfl,after,path,_,?_,⟨.call ?_ front ⟨args,_,rfl,output⟩ run,safe,events⟩⟩
  · rw [len]; split <;> decide
  · unfold Loader.events Binding.events
    split
    · exact .inr ⟨_,rfl⟩
    · exact .inl rfl

end Timer

end Discv5.ShellReceive.MacOS.X86_64
