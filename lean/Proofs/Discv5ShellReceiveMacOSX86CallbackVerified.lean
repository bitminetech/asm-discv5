import Proofs.Discv5ShellReceiveMacOSX86CallbackMemory

namespace Discv5.ShellReceive.MacOS.X86_64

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


open Discv5.ShellReceive (Event)

namespace Exchange

variable {i : Input} {c : ClockReply} {due : Nat}

variable {watch : Val → Prop} {q : Queue} {bitmap : Val} {anchor u : Cpu}
    {free : Cleanup.FreeABI} {release : ReleaseABI}


def CallbackVerified (watch : Val → Prop) (i : Input) (anchor u : Cpu)
    (q : Queue) (bitmap : Val) (l : Loader) (free : Cleanup.FreeABI) (release : ReleaseABI) :=
  ∃ tr v k xs events, CallbackRun i.s i.exports i.process u q bitmap free release tr v ∧ tr.length ≤ 11 ∧
    CallbackExit i.s i.process u v q ∧ k.binder = l.binder ∧
    LoadedAt anchor v i.exports k ∧ xs.length ≤ 21 ∧
    Guarded (SafeAccess watch) (SafeBoundary watch i.s.rip)
        (LinkedStep i.s.rip (continuation i.s)) (Perform i.s.rip i.exports)
      (Binding.ResolveEvent i.s.rip l.binder i.exports)
      (changeBytes l.writes u) xs events (changeBytes k.writes v)
      (callbackChecks anchor u i.process q bitmap free release) ∧
    CallbackResult i.s i.process (changeBytes l.writes u) (changeBytes k.writes v) q ∧
    CallbackFacts i.s.rip (continuation i.s) l.binder i.exports (changeBytes l.writes u)
      xs events (changeBytes k.writes v) ∧
    CallbackSafety watch i l (changeBytes l.writes u) xs events (changeBytes k.writes v)

def CanCancel (i : Input) (m : Mem) (q : Queue) (bitmap : Val) :=
  ∀ watch anchor u l, Dispatch i.s i.exports i.process m u →
    CallbackLoad watch i.s anchor u i.exports i.process l →
    CallbackSeparation i.s anchor i.process →
    ExternalPC i.s.rip l.binder → ExternalPC i.s.rip (continuation u) →
    ∀ free release, CallbackVerified watch i anchor u q bitmap l free release

theorem can_cancel {m : Mem} (g : Loans i) (layout : ExportLayout i.s.rip i.exports)
    (loc : Location i.s i.process q)
    (ready : CleanupReady i.s i.exports i.process m i.old q bitmap) :
    CanCancel i m q bitmap := by
  intro watch anchor u l dispatch load sep loader last free release
  obtain ⟨tr,v,k,xs,events,path,len,back,id,loaded,n,cert,result,facts⟩ :=
    ready.audit dispatch g.entry.layout g.set.toCleanupTargets loc load sep layout loader last free release
  exact ⟨tr,v,k,xs,events,path,len,back,id,loaded,n,cert,result,facts,
    callback_safety layout loader load cert⟩

def PauseData.unwind (v : Cpu) : Pause i c → Prop
  | .registration _ _ q _ => CanCancel i v.mem q.q 0
  | .pair _ _ r => CanCancel i v.mem r.q 0
  | .selected _ _ r a => CanCancel i v.mem r.q a.ptr
  | _ => Owns i.table i.req.socket

theorem pause_unwind (g : Loans i) (layout : ExportLayout i.s.rip i.exports)
    (p : Pause i c) (v : Cpu) (ready : p.cleanup v) : p.unwind v := by
  cases p with
  | registration _ _ q => exact can_cancel g layout q.loc ready
  | pair _ _ r => exact can_cancel g layout r.loc ready
  | selected _ _ r => exact can_cancel g layout r.loc ready
  | single | singleSocket | pairSocket | selectedSocket => exact g.socket

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.X86_64
