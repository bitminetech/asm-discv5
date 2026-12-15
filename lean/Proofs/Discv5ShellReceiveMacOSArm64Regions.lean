import Proofs.Discv5ShellReceiveMacOSArm64Delivered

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

/-- Bytes outside the fixed regions of a receive. The optional read
bitmap is accounted for separately for each allocation. -/
structure OutsideFixed (i : Input) (a : Address) : Prop where
  start : BeforeWait i.s a
  ordinary : ∀ j ∈ armImages, Binding.FirstApart (i.s.pc-Linked.base) (savedBase i.s) j a
  nested : ∀ j ∈ armImages, Binding.FirstApart (i.s.pc-Linked.base) (savedBase i.s-16) j a
  stack : Apart a (savedBase i.s) 272
  error : Apart a i.process.errnoAddress 4
  handler : Apart a (i.process.thread+8) 8
  socket : Apart a (i.s.readReg64 .x0) 8
  output : Apart a (i.s.readReg64 .x2) eventCapacity
  endpoint : (endpointAction (context i.s i.exports i.process)).apart i.s.pc a

def payloadWindow (i : Input) := PrivatePayload (i.s.readReg64 .x2) packetCapacity

def protectedBytes (i : Input) (clear : Address → Prop) (length : Nat) (a : Address) :=
  (OutsideFixed i a ∧ clear a) ∨ PrivatePayload (i.s.readReg64 .x2) length a

variable {a : Address} {clear : Address → Prop} {length : Nat}

theorem protected_cases (p : protectedBytes i clear length a) :
    OutsideFixed i a ∨ payloadWindow i a := by
  rcases p with ⟨outside,_⟩ | ⟨j,fit,lo,_,addr⟩
  · exact .inl outside
  exact .inr ⟨j,fit,lo,by unfold eventCapacity at fit;unfold packetCapacity;omega,addr⟩

theorem protected_tail (i : Input) (clear : Address → Prop) (length : Nat) :
    TailClear (protectedBytes i clear length) (i.s.readReg64 .x2) length := by
  rintro a (⟨outside,_⟩|payload) j fit past
  · exact outside.output j fit
  exact private_tail _ _ a payload j fit past

theorem LoadGrants.cover (h : LoadGrants (payloadWindow i) i l)
    (clear : Address → Prop) (length : Nat) :
    LoadGrants (protectedBytes i clear length) i l := by
  have split {a} (ha : protectedBytes i clear length a) := protected_cases ha
  have start : ∀ a, protectedBytes i clear length a → BeforeWait i.s a :=
    fun a ha => (split ha).elim (fun x => x.start) (h.before a)
  refine ⟨start,h.layout,h.binder,h.initial,
    ⟨h.area.stack,h.area.keep,fun a ha => (start a ha).code,?_,h.area.code,?_⟩,
    ⟨h.handler.keep,?_⟩,?_,⟨h.idle.keep,?_⟩,
    ⟨⟨h.payload.data.loader,?_⟩,h.payload.keep⟩,?_,h.nested,h.write⟩
  · refine ⟨fun a ha => (split ha).elim (fun x => x.ordinary) (h.area.routes.ordinary a),
      fun a ha => (split ha).elim (fun x => x.nested) (h.area.routes.nested a)⟩
  · rintro a (m|ha)
    · exact h.area.data a (.inl m)
    exact (split ha).elim (fun x => ⟨x.stack,x.error⟩) (fun p => h.area.data a (.inr p))
  · rintro a (m|ha)
    · exact h.handler.head a (.inl m)
    rcases split ha with x | p
    · exact x.handler
    exact h.handler.head a (.inr p)
  · rintro a (m|ha)
    · exact h.socket a (.inl m)
    rcases split ha with x | p
    · exact x.socket
    exact h.socket a (.inr p)
  · rintro a (m|ha)
    · exact h.idle.output a (.inl m)
    rcases split ha with x | p
    · exact fun j hj => x.output j (by unfold eventCapacity;omega)
    exact h.idle.output a (.inr p)
  · intro a ha
    rcases split ha with x | p
    · exact fun j hj => x.output j (by unfold eventCapacity;omega)
    exact h.payload.data.header a p
  · rintro a (m|ha)
    · exact h.child a (.inl m)
    exact (split ha).elim (fun x => x.endpoint) (fun p => h.child a (.inr p))

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.ARM64
