import ImportedProofs.Secp256k1Sign.DatagramGateARM64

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

inductive Completion (l : LinkLayout) (s t u v : Arm64.State) (b : Buffers) (i : Input) :
    Option ChildTrace → Arm64.State → Prop where
  | drop (result : Discarded l s t u v i) :
      Completion l s t u v b i none (runDecoded (block l .exit) (decideRoute l v))
  | handle {msg : Delivery} {es y}
      (arrival : Arrived l s t u v b i msg)
      (client : Service b i msg (dispatchTo l msg.destination (decideRoute l v)))
      (station : Station l s client)
      (done : CompletedService l s client es y) :
      Completion l s t u v b i (some es) (finishAt l msg.destination y)

theorem Completion.result {tr final}
    (h : Completion l s t u v b i tr final) :
    (reference i).map Delivery.destination = tr.map ChildTrace.handler ∧
    FrontRun l s.pc s t u ∧ RouteRun l s.pc v ∧
    RecordBuild.ARM64.Returned s final ∧
    (reference i = none → final.mem = v.mem) := by
  cases h with
  | drop r =>
    refine ⟨by rw [r.bad]; rfl,r.front,r.route,r.abi,fun _ => r.memory⟩
  | handle a g _ done =>
    refine ⟨?_,a.front,a.route,done.abi,?_⟩
    · rw [a.selected,Option.map_some,Option.map_some,done.run.destination]
    · rw [a.selected]
      simp

theorem RouteAccess.finish (h : RouteAccess s t u a env tick)
    (copies : CopiedPacket l b i s t u xs ys)
    (path : Routed a env tick events v) : ∃ tr final, Completion l s t u v b i tr final := by
  cases selected : reference i with
  | none => exact ⟨_,_,.drop (h.discard copies path selected)⟩
  | some msg =>
    have arrival := h.arrive copies path selected
    obtain ⟨client,station⟩ := h.station path arrival
    obtain ⟨_,_,done⟩ := station.complete
    exact ⟨_,_,.handle arrival client station done⟩

theorem RouteAccess.complete (h : RouteAccess s t u a env tick)
    (copies : CopiedPacket l b i s t u xs ys) :
    ∃ events v tr final, Routed a env tick events v ∧ Completion l s t u v b i tr final := by
  obtain ⟨v,_,events,path,_⟩ := h.next.pair h.next
  obtain ⟨tr,final,done⟩ := h.finish copies path
  exact ⟨events,v,tr,final,path,done⟩

end Discv5.OnDatagram.ARM64
