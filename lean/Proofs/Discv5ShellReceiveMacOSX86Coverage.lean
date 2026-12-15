import Proofs.Discv5ShellReceiveMacOSX86Regions
import Proofs.Discv5ShellReceiveMacOSX86ExchangeAudit
import Proofs.Discv5ShellReceiveMacOSX86PublicPair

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

open Discv5.ShellReceive (eventCapacity packetCapacity)

def clearSet (p : Val) (x y : Val) (a : Val) :=
  ApartBytes p a (bitmapBytes x y)

theorem cover_bitmap {p : Val} {x y : Val} (length : Nat)
    (h : BitmapArea (payloadWindow i) i.s i.process p x y) :
    BitmapArea (protectedBytes i (clearSet p x y) length) i.s i.process p x y := by
  refine ⟨?_,h.keep⟩
  rintro a (m|⟨_,clear⟩|⟨j,fit,lo,_,addr⟩)
  · exact h.data a (.inl m)
  · exact clear
  exact h.data a (.inr ⟨j,fit,lo,by unfold eventCapacity at fit;unfold packetCapacity;omega,addr⟩)

def ResponseData.clear : Response i c → Val → Prop
  | .selected _ _ r a .. => clearSet a.ptr (socketWord i.s) r.q.fd.toBitVec
  | _ => fun _ => True

/-- The portion preceding any padding stores. On native failure the
entire payload window stays protected, including possible partial writes. -/
def ResponseData.limit : Response i c → Nat
  | .single _ _ _ _ _ _ udp | .pair _ _ _ _ _ _ udp | .selected _ _ _ _ _ _ udp =>
    udp.reply.value.toNat
  | _ => packetCapacity

def ResponseData.heap : Response i c → Prop
  | .selected _ _ r a .. => BitmapArea (payloadWindow i) i.s i.process a.ptr (socketWord i.s) r.q.fd.toBitVec
  | _ => True

def ResponseData.watch (r : Response i c) := protectedBytes i r.clear r.limit

theorem ResponseData.cover (r : Response i c) (h : r.heap) : r.space r.watch := by
  cases r
  · exact protected_tail _ _ _
  · trivial
  · trivial
  · exact protected_tail _ _ _
  · trivial
  · exact ⟨protected_tail _ _ _,cover_bitmap _ h⟩

def PauseData.clear : Pause i c → Val → Prop
  | .selected _ _ r a | .selectedSocket _ _ r a .. => clearSet a.ptr (socketWord i.s) r.q.fd.toBitVec
  | _ => fun _ => True

def PauseData.watch (p : Pause i c) := protectedBytes i p.clear packetCapacity

theorem PauseData.cover (p : Pause i c) (h : p.heap (payloadWindow i)) : p.heap p.watch := by
  cases p
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · exact cover_bitmap _ h
  · exact cover_bitmap _ h

theorem complete_covered (g : Loans i) (load : LoadGrants (payloadWindow i) i l)
    (outside : ExternalPC i.s.rip (continuation i.s))
    (r : Response i c) (heap : r.heap) : CompleteAudit r.watch r l :=
  complete_audit g (load.cover _ _) outside r (r.cover heap)

theorem pause_covered (g : Loans i) (load : LoadGrants (payloadWindow i) i l)
    (p : Pause i c) (heap : p.heap (payloadWindow i)) : PauseAudit p.watch p l :=
  pause_audit g (load.cover _ _) p (p.cover heap)

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.X86_64
