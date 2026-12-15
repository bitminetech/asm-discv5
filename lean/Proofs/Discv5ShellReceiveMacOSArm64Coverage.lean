import Proofs.Discv5ShellReceiveMacOSArm64Regions
import Proofs.Discv5ShellReceiveMacOSArm64ExchangeAudit
import Proofs.Discv5ShellReceiveMacOSArm64PublicPair

namespace Discv5.ShellReceive.MacOS.ARM64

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

open Discv5.ShellReceive (eventCapacity packetCapacity)

def clearSet (p : Address) (x y : BitVec 32) (a : Address) :=
  Apart a p (bitmapBytes x y)

theorem cover_bitmap {p : Address} {x y : BitVec 32} (length : Nat)
    (h : BitmapArea (payloadWindow i) (context i.s i.exports i.process) p x y) :
    BitmapArea (protectedBytes i (clearSet p x y) length) (context i.s i.exports i.process) p x y := by
  refine ⟨?_,h.keep⟩
  rintro a (m|⟨_,clear⟩|⟨j,fit,lo,_,addr⟩)
  · exact h.data a (.inl m)
  · exact clear
  exact h.data a (.inr ⟨j,fit,lo,by unfold eventCapacity at fit;unfold packetCapacity;omega,addr⟩)

def ResponseData.clear : Response i samples → Address → Prop
  | .selected _ _ r a .. => clearSet a.addr (readFD i.req) (timerFD r.queue)
  | _ => fun _ => True

/-- The portion preceding any padding stores. On native failure the
entire payload window stays protected, including possible partial writes. -/
def ResponseData.limit : Response i samples → Nat
  | .single _ _ _ _ _ _ udp | .pair _ _ _ _ _ _ udp | .selected _ _ _ _ _ _ udp =>
    udp.reply.value.toNat
  | _ => packetCapacity

def ResponseData.heap : Response i samples → Prop
  | .selected _ _ r a .. => BitmapArea (payloadWindow i) (context i.s i.exports i.process) a.addr (readFD i.req) (timerFD r.queue)
  | _ => True

def ResponseData.watch (r : Response i samples) := protectedBytes i r.clear r.limit

theorem ResponseData.cover (r : Response i samples) (h : r.heap) : r.space r.watch := by
  cases r
  · exact protected_tail _ _ _
  · trivial
  · trivial
  · exact protected_tail _ _ _
  · trivial
  · exact ⟨protected_tail _ _ _,cover_bitmap _ h⟩

def PauseData.clear : Pause i samples → Address → Prop
  | .selected _ _ r a | .selectedSocket _ _ r a .. => clearSet a.addr (readFD i.req) (timerFD r.queue)
  | _ => fun _ => True

def PauseData.watch (p : Pause i samples) := protectedBytes i p.clear packetCapacity

theorem PauseData.cover (p : Pause i samples) (h : p.heap (payloadWindow i)) : p.heap p.watch := by
  cases p
  · trivial
  · trivial
  · trivial
  · trivial
  · trivial
  · exact cover_bitmap _ h
  · exact cover_bitmap _ h

theorem complete_covered (g : Grants i) (load : LoadGrants (payloadWindow i) i l)
    (outside : ExternalPC i.s.pc (i.s.readReg64 .lr))
    (r : Response i samples) (heap : r.heap) : CompleteAudit r.watch r l :=
  complete_audit g (load.cover _ _) outside r (r.cover heap)

theorem pause_covered (g : Grants i) (load : LoadGrants (payloadWindow i) i l)
    (p : Pause i samples) (heap : p.heap (payloadWindow i)) : PauseAudit p.watch p l :=
  pause_audit g (load.cover _ _) p (p.cover heap)

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.ARM64
