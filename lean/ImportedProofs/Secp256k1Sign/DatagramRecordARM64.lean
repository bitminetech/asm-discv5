import ImportedProofs.Secp256k1Sign.DatagramExecutionARM64

namespace Discv5.OnDatagram.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Copy.ARM64 (Completed Entry)
open Discv5.Imported.Secp256k1LiftX.ARM64 (SaveAccess)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Discv5.PacketDecode.ARM64 (stackBuffer)
open Crypto.Baseline (Region)

set_option maxHeartbeats 6200000
set_option maxRecDepth 54000
attribute [local irreducible] runDecoded Memory.read8 Memory.read64 dispatch normalized

variable {l : LinkLayout} {b : Buffers} {i : Input} {s t u : State}
  {xs ys : List Copy.ARM64.Observation}


variable {d : Decoder} {v : State}
  {a : Landing d l s.pc (s.sp-96) b i (toDecoder l u)}
  {env : a.entry.call.Environment} {tick : Nat} {events : List InstructionObservation}

variable {q : Ticket l d b i s} {a : Through q}
  {tr : Option ChildTrace} {final : Arm64.State} {rest : List InstructionObservation}

/-- On success the selected service receives the decoded header, packet,
    canonical sender and empty message buffer. The caller's epilogue leaves
    the callee's memory intact. -/
def Agrees (a : Through q) (tr : Option ChildTrace) (final : Arm64.State) : Prop :=
  Stored b i (toDecoder l a.u).mem ∧
  (reference i).map Delivery.destination = tr.map ChildTrace.handler ∧
  (reference i = none → tr = none ∧ final.mem = a.v.mem) ∧
  ∀ d₁, reference i = some d₁ →
    ∃ es y, ∃ h : Service b i d₁ (dispatchTo l d₁.destination (decideRoute l a.v)),
      tr = some es ∧ Entered l s.pc (s.sp-96) b i d₁ (dispatchTo l d₁.destination (decideRoute l a.v)) ∧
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
    RecordBuild.ARM64.Returned s final :=
  log.completion.result.2.2.2.1

theorem Logged.inside (log : Logged a tr final rest) :
    contained s b (a.localEvents ++ rest) := by
  rw [contained_append]
  refine ⟨a.inside,?_⟩
  cases log with
  | drop _ => simp [contained]
  | handle _ _ _ done => exact done.tail.inside

theorem Logged.count (log : Logged a tr final rest) :
    (a.localEvents ++ rest).length ≤ 61 := by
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
    RecordChange.ARM64.Protected scope ((a.localEvents ++ rest).map observedAccessEvent) :=
  h.protected log.inside

theorem Journey.log (j : Journey q) :
    ∃ rest, Logged j.through j.child j.final rest := by
  have typed : ∀ {es y}, Completion l s j.through.t j.through.u j.through.v b i es y →
      ∃ rest, Logged j.through es y rest := by
    intro es y h
    cases h with
    | drop path => exact ⟨_,.drop path⟩
    | handle arr h station done => exact ⟨_,.handle arr h station done⟩
  exact typed j.done

end Discv5.OnDatagram.ARM64
