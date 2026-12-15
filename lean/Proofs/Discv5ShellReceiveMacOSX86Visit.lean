import Proofs.Discv5ShellReceiveMacOSX86SafeInvocation
import Proofs.Discv5ShellReceiveMacOSGuarded
import Proofs.Discv5ShellReceiveMacOSX86LoadedAt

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

def Loader.events (l : Loader) (s : Cpu) (i : Image UInt8) :=
  Binding.events i (sp s-8-16) (l.flags i.pointerSlot)

def Visit (watch : Val → Prop) (s u : Cpu) (exports : String → Val) (site : Site pc op) (arg : NativeRequest)
    (abi : NativeVolatile) (r : Return) (v : Cpu) (l : Loader)
    (effect : Cpu → Return → Prop) :=
  let next := l.advance s exports site.image
  let reply := Binding.replyWith next.writes r
  let calls := l.events s site.image
  let action := Action.native op arg (sp s-8) (s.rip+BitVec.ofNat 64 (pc+5)) abi reply
  LoadedAt s v exports next ∧ next.flags site.image.pointerSlot = false ∧
    ∃ path dest, path.length = (if l.flags site.image.pointerSlot then 7 else 2) ∧
      Binding.Run s.rip (continuation s) l.binder exports (changeBytes l.writes u) path calls dest ∧
      dest.rip = exports op.symbol ∧ request op dest = arg ∧ effect dest reply ∧
      Binding.Run s.rip (continuation s) l.binder exports (changeBytes l.writes u) path
        (calls ++ [.inl action]) (changeBytes next.writes v) ∧
      (∀ o ∈ path, SafeAccess watch o) ∧
      ∀ e ∈ calls ++ [.inl action], SafeBoundary watch s.rip e

theorem Invocation.visit (h : Invocation s exports site u arg abi r xs v)
    (atSite : At s exports u pc) (layout : Layout s p)
    (current : LoadedAt s u exports l) (area : LoadArea watch s p)
    (native : Preserves s p u.mem r.memory)
    {effect : Cpu → Return → Prop}
    (output : ∀ writes, Binding.Supported s.rip (sp s-8) writes →
      ∀ w : Cpu, Binding.SameBytes (Binding.overlay writes (pushed s pc u.mem)) w.mem →
        effect w (Binding.replyWith writes r)) :
    Visit watch s u exports site arg abi r v l effect := by
  obtain ⟨grant,after⟩ := h.loaded current area native
  obtain ⟨front,pos,args,mem,run⟩ := h.physical atSite layout grant
  refine ⟨after,clear_here _ _,_,_,?_,front,pos,args,output _ after.support _ mem,run,
    h.safe_path atSite area.guardCode area.routes,
    service_events (site := site) area.routes⟩
  rw [List.length_cons,Binding.route_length]
  split <;> rfl

end Timer

end Discv5.ShellReceive.MacOS.X86_64
