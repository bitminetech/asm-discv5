import ImportedProofs.Secp256k1Sign.DatagramExecutionX86_64

namespace Discv5.OnDatagram.X86_64

open X86
open Discv5.Copy.X86_64 (Grants Completed Entry Observation)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (savedBase frame_saved_outside frame_saved_memory store64_outside)
open Crypto.ChaCha20.X86_64 (execute)

set_option maxHeartbeats 6200000
set_option maxRecDepth 54000
attribute [local irreducible] execute Mem.readSize Mem.writeSize normalized

variable {l : LinkLayout} {b : Buffers} {i : Input} {s t u : Cpu}
  {xs ys : List Observation} {f g : Grants}


open Crypto.Baseline (Authority)
open Crypto.Poly1305.X86_64 (DataGrants)
open Discv5.IDVerify.X86_64.CallerABI (returnPC Returned)
open Discv5.PacketDecode.X86_64 (NativeSchedule NativeEvent)

variable {d : PacketDecode.X86_64.Program} {A : Authority} {v : Cpu}
  {a : Landing d l s.rip (s.regs.rsp-64+8) b i (toDecoder l u)}
  {env : a.entry.call.Environment} {tick : Nat} {events : List NativeEvent}

variable {q : Ticket A l d b i f g s} {a : Through q}
  {tr : Option ChildTrace} {final : X86.Cpu} {rest : List Crypto.X86_64.Event}

/-- On success the selected service receives the decoded header, packet,
    canonical sender and empty message buffer. The caller's epilogue leaves
    the callee's memory intact. -/
def Agrees (a : Through q) (tr : Option ChildTrace) (final : X86.Cpu) : Prop :=
  Stored b i (byteView (toDecoder l a.u).mem) ∧
  (reference i).map Delivery.destination = tr.map ChildTrace.handler ∧
  (reference i = none → tr = none ∧ final.mem = a.v.mem) ∧
  ∀ d₁, reference i = some d₁ →
    ∃ es y, ∃ h : Service b i d₁ (dispatchTo l d₁.destination (decideRoute l a.v)),
      tr = some es ∧ Entered l s.rip (s.regs.rsp-56) b i d₁ (dispatchTo l d₁.destination (decideRoute l a.v)) ∧
      ChildRun h es y ∧ ChildReport h es y ∧ final.mem = y.mem

theorem Logged.agrees (log : Logged a tr final rest) : Agrees a tr final := by
  refine ⟨a.front.landing.stored,log.completion.result.1,?_,?_⟩
  · intro bad
    cases log with
    | drop path => exact ⟨rfl,path.memory⟩
    | handle arr _ _ _ => rw [arr.selected] at bad; contradiction
  · intro d₁ yes
    cases log with
    | drop path => rw [path.bad] at yes; contradiction
    | handle arr h _ done =>
      rw [arr.selected] at yes
      cases Option.some.inj yes
      exact ⟨_,_,h,rfl,arr.site,done.run,done.report,done.memory⟩

theorem Logged.returns (log : Logged a tr final rest) :
    ∃ before, Returned s before final ∧ final.mem = before.mem :=
  log.completion.result.2.2.2.1

theorem Logged.inside (log : Logged a tr final rest) :
    contained s b (a.localEvents ++ rest) := by
  rw [contained_append]
  refine ⟨a.inside,?_⟩
  cases log with
  | drop _ => simp [contained]
  | handle _ _ _ done => exact done.tail.inside

theorem Logged.count (log : Logged a tr final rest) :
    (a.localEvents ++ rest).length ≤ 56 := by
  rw [List.length_append,a.count]
  have fit := a.cost
  cases log with
  | drop path =>
    rw [route,path.bad] at fit
    simpa only [Option.map_none,afterCall,List.flatMap_nil] using fit
  | handle arr _ _ _ =>
    rw [route,arr.selected,Option.map_some] at fit
    rw [exit_count]
    exact fit

theorem Logged.protected {scope} (log : Logged a tr final rest) (h : FrameRights scope s b) :
    RecordChange.X86_64.Protected scope ((a.localEvents ++ rest).map RecordBuild.X86_64.reported) :=
  h.protected log.inside

theorem Journey.log (j : Journey q) :
    ∃ rest, Logged j.through j.child j.final rest := by
  have typed : ∀ {es y}, Completion A l s j.through.t j.through.u j.through.v b i es y →
      ∃ rest, Logged j.through es y rest := by
    intro es y h
    cases h with
    | drop path => exact ⟨_,.drop path⟩
    | handle arr h station done => exact ⟨_,.handle arr h station done⟩
  exact typed j.done

end Discv5.OnDatagram.X86_64
