import Proofs.Discv5ShellReceiveMacOSArm64RestoreSplit
import Proofs.Discv5ShellReceiveMacOSArm64NativeCut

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


open Discv5.ShellReceive (Event)

namespace Exchange

variable {i : Input} {samples : ClockSamples} {due : Nat}

/-- Loading, stack and separation obligations independent of the native
replies. Heap storage is supplied only when an allocation succeeds. -/
structure LoadGrants (watch : Address → Prop) (i : Input) (l : Loader) : Prop where
  before : ∀ a, watch a → BeforeWait i.s a
  layout : ExportLayout i.s.pc i.exports
  binder : ExternalPC i.s.pc l.binder
  initial : InitialLoader i.s i.exports i.process l
  area : LoadArea watch (context i.s i.exports i.process)
  handler : HandlerArea watch (context i.s i.exports i.process)
  socket : SocketBytes watch i.s
  idle : IdleArea watch (context i.s i.exports i.process)
  payload : ReceiveArea watch (context i.s i.exports i.process)
  child : ChildArea watch (context i.s i.exports i.process)
  nested : NestedArea (context i.s i.exports i.process)
  write : NestedWrite (context i.s i.exports i.process) i.s.mem

def ResponseData.space (watch : Address → Prop) : Response i samples → Prop
  | .single _ _ _ _ _ _ udp | .pair _ _ _ _ _ _ udp =>
    TailClear watch (i.s.readReg64 .x2) udp.reply.value.toNat
  | .selected _ _ r a _ _ udp =>
    TailClear watch (i.s.readReg64 .x2) udp.reply.value.toNat ∧
    BitmapArea watch (context i.s i.exports i.process) a.addr (readFD i.req) (timerFD r.queue)
  | _ => True

/-- The event named by the interaction reference is present at physical
return. The loader, export calls and endpoint child share one schedule. -/
def Delivered (watch : Address → Prop) (r : Response i samples) (l : Loader) (trace : Trace) (event : Event) :=
  let s := i.s
  let exports := i.exports
  let api := i.api
  let c := context s exports i.process
  let k := l.advance c timebaseImport
  let xs := firstPath s (l.flags timebaseImport.pointerSlot)
  let events := l.events c timebaseImport
  let out := savedBase s + 216
  let copy := fun m => timebaseReturn m out samples.params.numerator samples.params.denominator
  ∃ w dest j checks z ys more,
    BeforeImport s exports api samples trace w ∧ GuardChoice c samples k j checks ∧
    Now.ReturnedFrame s z ∧ EventImage z.mem (s.readReg64 .x2) event ∧
    (xs ++ ys).length ≤ 426 ∧
    dest.pc = exports NativeService.timebase.symbol ∧ request .timebase dest = .timebase out ∧
    Physical s exports api l.binder samples l.writes trace xs events dest ∧
    Physical s exports api l.binder samples l.writes trace xs
      (events ++ [.inl (.native .timebase (.timebase out) (savedBase s) (sitePC s.pc 13)
        samples.scale (copy dest.mem))]) (changeBytes k.writes (afterScale s w samples)) ∧
    Guarded (SafeAccess watch) (SafeBoundary watch s.pc)
        (LinkedStep s.pc (s.readReg64 .lr)) (Perform s.pc exports)
      (Binding.ResolveEvent s.pc l.binder exports) (changeBytes k.writes (afterScale s w samples))
      ys more z (r.contracts checks) ∧
    Physical s exports api l.binder samples l.writes trace (xs ++ ys)
      ((events ++ [.inl (.native .timebase (.timebase out) (savedBase s) (sitePC s.pc 13)
        samples.scale (copy dest.mem))]) ++ more) z

def Delivery (watch : Address → Prop) (r : Response i samples) (l : Loader) (trace : Trace) :=
  ∃ event, r.finish = .returned event ∧ Delivered watch r l trace event

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.ARM64
