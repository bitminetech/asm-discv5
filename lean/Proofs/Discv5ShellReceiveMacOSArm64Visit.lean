import Proofs.Discv5ShellReceiveMacOSArm64SafeInvocation
import Proofs.Discv5ShellReceiveMacOSGuarded
import Proofs.Discv5ShellReceiveMacOSArm64LoadedAt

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

def Loader.events (l : Loader) (c : Context) (i : Image (BitVec 32)) :=
  Binding.events i (c.sp-16) (l.flags i.pointerSlot)

def Visit (watch : Address → Prop) (c : Context) (site : Service.Site n op) (s : State) (arg : Request)
    (abi : ABICompletion) (r : ServiceReturn) (t : State) (l : Loader)
    (effect : State → ServiceReturn → Prop) :=
  let next := l.advance c site.image
  let reply := Binding.replyWith next.writes r
  let calls := l.events c site.image
  let action := Action.native op arg c.sp (sitePC c.base (n+1)) abi reply
  LoadedAt c t next ∧ next.flags site.image.pointerSlot = false ∧
    ∃ xs dest, xs.length = (if l.flags site.image.pointerSlot then 12 else 4) ∧
      Binding.Run c.base c.stop l.binder c.exports (changeBytes l.writes s) xs calls dest ∧
      dest.pc = c.exports op.symbol ∧ request op dest = arg ∧ effect dest reply ∧
      Binding.Run c.base c.stop l.binder c.exports (changeBytes l.writes s) xs
        (calls ++ [.inl action]) (changeBytes next.writes t) ∧
      (∀ o ∈ xs, SafeAccess watch o) ∧
      ∀ e ∈ calls ++ [.inl action], SafeBoundary watch c.base e

theorem Invocation.visit (h : Invocation c site s arg abi r tr t) (active : Active c s)
    (current : LoadedAt c s l) (area : LoadArea watch c)
    (native : Changes (localWrite c) s.mem r.memory)
    {effect : State → ServiceReturn → Prop}
    (output : ∀ writes, Binding.Supported (c.base-Linked.base) c.sp writes →
      ∀ u : State, u.mem = Binding.overlay writes s.mem → effect u (Binding.replyWith writes r)) :
    Visit watch c site s arg abi r t l effect := by
  obtain ⟨grant,after⟩ := h.loaded active current area native
  obtain ⟨front,pc,args,mem,run⟩ := h.physical active grant
  refine ⟨after,clear_here _ _,_,_,?_,front,pc,args,output _ after.support _ mem,run,
    h.safe_path active area.guardCode area.routes,
    service_events (site := site) area.routes⟩
  rw [List.length_cons,Binding.route_length]
  split <;> rfl

end Timer

end Discv5.ShellReceive.MacOS.ARM64
