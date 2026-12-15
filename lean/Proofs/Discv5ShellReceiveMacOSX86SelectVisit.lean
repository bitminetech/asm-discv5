import Proofs.Discv5ShellReceiveMacOSX86SelectOverlay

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

open Discv5.ShellReceive.MacOSQueue (Queue CancelState)


variable {process : ProcessView} {p x y : Val} {old : CancelState} {q : Queue} {size : Nat}

variable {origin due : Nat} {result : SelectCompletion due origin}

def selectCheck (s : Cpu) (process : ProcessView) (old : CancelState) (q : Queue)
    (p x : Val) (abi : NativeVolatile) (out : SelectOutput result) : Contract :=
  expects .select (waitSet p x q.fd.toBitVec) (sp s-8) (s.rip+552) abi (fun dest reply =>
    ReadySet s process old q p x dest.mem ∧
    Binding.SameReply reply ⟨out.value,selectedMem process dest.mem p x q.fd.toBitVec result⟩)

theorem Invocation.select_stage {out : SelectOutput result}
    (call : Invocation s exports Site.selectWait u (waitSet p x q.fd.toBitVec) abi
      (waitReply s process u.mem p x q.fd.toBitVec out) xs v)
    (h : At s exports u 547) (a : Layout s process) (ready : ReadySet s process old q p x u.mem)
    (space : SetSpace s process p x q.fd.toBitVec)
    (current : LoadedAt s u exports l) (area : LoadArea watch s process)
    (ha : HandlerArea watch s process) (heap : BitmapArea watch s process p x q.fd.toBitVec) :
    Stage watch s exports u v l (l.advance s exports Site.selectWait.image) 7
      [selectCheck s process old q p x abi out] := by
  apply Visit.stage (site := Site.selectWait)
  apply call.area_visit h a current area heap.keep (select_delta s process u.mem p x q.fd.toBitVec result)
  intro writes support dest eq
  exact ⟨(ready.push a space 547).edited area ha heap support eq,
    rfl,select_overlay area heap support eq result⟩

theorem select_arrival (h : At s exports u 547) (a : Layout s process)
    (args : stackRequest .select u = waitSet p x q.fd.toBitVec)
    (ready : ReadySet s process old q p x u.mem) (space : SetSpace s process p x q.fd.toBitVec)
    (current : LoadedAt s u exports l) (area : LoadArea watch s process)
    (ha : HandlerArea watch s process) (heap : BitmapArea watch s process p x q.fd.toBitVec)
    (abi : NativeVolatile) :
    ∃ xs dest, xs.length ≤ 7 ∧ dest.rip = exports Service.select.symbol ∧
      request .select dest = waitSet p x q.fd.toBitVec ∧ ReadySet s process old q p x dest.mem ∧
      Binding.Run s.rip (continuation s) l.binder exports (changeBytes l.writes u) xs
        (l.events s Site.selectWait.image) dest ∧
      (∀ o ∈ xs, SafeAccess watch o) ∧
      (∀ e ∈ l.events s Site.selectWait.image, SafeBoundary watch s.rip e) := by
  have start : Stage watch s exports u u l l 0 [] := ⟨rfl,current,[],[],by decide,.block (.done _) (by simp)⟩
  obtain ⟨xs,dest,n,pc,arg,mem,run⟩ := start.arrive area h a Site.selectWait args abi
  exact ⟨xs,dest,n,pc,arg,(ready.push a space 547).edited area ha heap
    (current.support_after Site.selectWait) mem,run⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
