import Proofs.Discv5ShellReceiveMacOSX86Delivered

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

/-- Bytes outside the fixed regions of a receive. The optional read
bitmap is accounted for separately for each allocation. -/
structure OutsideFixed (i : Input) (a : Val) : Prop where
  start : BeforeWait i.s a
  ordinary : ∀ j ∈ intelImages, Binding.FirstApart i.s.rip (sp i.s-8) j a
  nested : ∀ j ∈ intelImages, Binding.FirstApart i.s.rip (sp i.s-8-16) j a
  inner : WordApart (sp i.s-8-16) a
  link : WordApart (sp i.s-8) a
  stack : ApartBytes (sp i.s) a 216
  saves : ∀ j ≤ 6, WordApart (Discv5.Bucket.X86_64.spillAddress i.s j) a
  error : ApartBytes i.process.errnoAddress a 4
  handler : WordApart (i.process.thread+8) a
  socket : WordApart i.s.regs.rdi a
  output : ApartBytes i.s.regs.rdx a eventCapacity
  endpoint : (endpointAction i.s).apart i.s.rip a

def payloadWindow (i : Input) := PrivatePayload i.s.regs.rdx packetCapacity

def protectedBytes (i : Input) (clear : Val → Prop) (length : Nat) (a : Val) :=
  (OutsideFixed i a ∧ clear a) ∨ PrivatePayload i.s.regs.rdx length a

variable {a : Val} {clear : Val → Prop} {length : Nat}

theorem protected_cases (p : protectedBytes i clear length a) :
    OutsideFixed i a ∨ payloadWindow i a := by
  rcases p with ⟨outside,_⟩ | ⟨j,fit,lo,_,addr⟩
  · exact .inl outside
  exact .inr ⟨j,fit,lo,by unfold eventCapacity at fit;unfold packetCapacity;omega,addr⟩

theorem protected_tail (i : Input) (clear : Val → Prop) (length : Nat) :
    TailClear (protectedBytes i clear length) i.s.regs.rdx length := by
  rintro a (⟨outside,_⟩|payload) j fit past
  · exact (outside.output j fit).symm
  exact private_tail _ _ a payload j fit past

theorem LoadGrants.cover (h : LoadGrants (payloadWindow i) i l)
    (clear : Val → Prop) (length : Nat) :
    LoadGrants (protectedBytes i clear length) i l := by
  have split {a} (ha : protectedBytes i clear length a) := protected_cases ha
  have start : ∀ a, protectedBytes i clear length a → BeforeWait i.s a :=
    fun a ha => (split ha).elim (fun x => x.start) (h.before a)
  refine ⟨start,h.layout,h.binder,h.initial,
    ⟨h.area.stack,h.area.keep,fun a ha => (start a ha).code,?_,h.area.code,?_⟩,
    ?_,?_,⟨h.idle.keep,?_,?_⟩,
    ⟨⟨h.payload.data.loader,?_⟩,h.payload.keep⟩,?_,h.nested,h.apart⟩
  · refine ⟨fun a ha => (split ha).elim (fun x => x.ordinary) (h.area.routes.ordinary a),
      fun a ha => (split ha).elim (fun x => x.nested) (h.area.routes.nested a),
      fun a ha => (split ha).elim (fun x => x.link) (h.area.routes.link a),?_,
      fun a ha => (split ha).elim (fun x => x.inner) (h.area.routes.inner a)⟩
    intro a ha
    rcases split ha with x | p
    · rw [BitVec.sub_add_cancel]
      exact fun j hj => x.stack j (by omega)
    exact h.area.routes.extra a p
  · rintro a (m|ha)
    · exact h.area.data a (.inl m)
    exact (split ha).elim (fun x => ⟨x.link,x.stack,x.error⟩) (fun p => h.area.data a (.inr p))
  · rintro a (m|ha)
    · exact h.handler a (.inl m)
    rcases split ha with x | p
    · exact x.handler
    exact h.handler a (.inr p)
  · rintro a (m|ha)
    · exact h.socket a (.inl m)
    rcases split ha with x | p
    · exact x.socket
    exact h.socket a (.inr p)
  · rintro a (m|ha)
    · exact h.idle.output a (.inl m)
    rcases split ha with x | p
    · exact ⟨fun j hj => x.output j (by unfold eventCapacity;omega),
        part_frame x.output 8 8 (by decide),part_frame x.output 16 8 (by decide)⟩
    exact h.idle.output a (.inr p)
  · rintro a (m|ha)
    · exact h.idle.spills a (.inl m)
    rcases split ha with x | p
    · exact x.saves
    exact h.idle.spills a (.inr p)
  · intro a ha
    rcases split ha with x | p
    · exact fun j hj => x.output j (by unfold eventCapacity;omega)
    exact h.payload.data.header a p
  · rintro a (m|ha)
    · exact h.child a (.inl m)
    exact (split ha).elim (fun x => x.endpoint) (fun p => h.child a (.inr p))

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.X86_64
