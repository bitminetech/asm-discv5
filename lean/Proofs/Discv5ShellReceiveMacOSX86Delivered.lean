import Proofs.Discv5ShellReceiveMacOSX86RestoreSplit
import Proofs.Discv5ShellReceiveMacOSX86NativeCut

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


open Discv5.ShellReceive (Event)

namespace Exchange

variable {i : Input} {c : ClockReply} {due : Nat}

open Discv5.ShellReceive.X86_64.Linux (EventImage)

/-- Loading, stack and separation obligations independent of the native
replies. Heap storage is supplied only when an allocation succeeds. -/
structure LoadGrants (watch : Val → Prop) (i : Input) (l : Loader) : Prop where
  before : ∀ a, watch a → BeforeWait i.s a
  layout : ExportLayout i.s.rip i.exports
  binder : ExternalPC i.s.rip l.binder
  initial : InitialLoader i.s i.exports l
  area : LoadArea watch i.s i.process
  handler : HandlerArea watch i.s i.process
  socket : SocketArea watch i.s
  idle : IdleArea watch i.s
  payload : ReceiveArea watch i.s i.process
  child : ChildArea watch i.s
  nested : NestedArea i.s
  apart : SocketEventApart i.s

def ResponseData.space (watch : Val → Prop) : Response i c → Prop
  | .single _ _ _ _ _ _ udp | .pair _ _ _ _ _ _ udp =>
    TailClear watch i.s.regs.rdx udp.reply.value.toNat
  | .selected _ _ r a _ _ udp =>
    TailClear watch i.s.regs.rdx udp.reply.value.toNat ∧
    BitmapArea watch i.s i.process a.ptr (socketWord i.s) r.q.fd.toBitVec
  | _ => True

/-- The event named by the interaction reference is present at physical
return. The loader, export calls and endpoint child share one schedule. -/
def Delivered (watch : Val → Prop) (r : Response i c) (l : Loader) (trace : Trace) (event : Event) :=
  let s := i.s
  let exports := i.exports
  let api := i.api
  ∃ u v ys events, Decision s exports c u ∧
    Physical s exports api l.binder c l.writes trace (guardTrace s) [] (changeBytes l.writes u) ∧
    Restored s v ∧ EventImage s v event ∧
    (guardTrace s ++ ys).length ≤ 283 ∧
    Guarded (SafeAccess watch) (SafeBoundary watch s.rip)
        (LinkedStep s.rip (continuation s)) (Perform s.rip exports)
      (Binding.ResolveEvent s.rip l.binder exports) (changeBytes l.writes u) ys events v r.contracts ∧
    Physical s exports api l.binder c l.writes trace (guardTrace s ++ ys) events v

def Delivery (watch : Val → Prop) (r : Response i c) (l : Loader) (trace : Trace) :=
  ∃ event, r.finish = .returned event ∧ Delivered watch r l trace event

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.X86_64
