import ImportedProofs.Secp256k1Sign.DatagramGateX86_64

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

inductive Completion (A : Authority) (l : LinkLayout) (s t u v : X86.Cpu) (b : Buffers) (i : Input) :
    Option ChildTrace → X86.Cpu → Prop where
  | drop (result : Discarded A l s t u v i) :
      Completion A l s t u v b i none (execute (block l .exit) (decideRoute l v))
  | handle {msg : Delivery} {es y}
      (arrival : Arrived A l s t u v b i msg)
      (client : Service b i msg (dispatchTo l msg.destination (decideRoute l v)))
      (station : Station A l s client)
      (done : CompletedService A l s client es y) :
      Completion A l s t u v b i (some es) (finishAt l msg.destination y)

theorem Completion.result {tr final}
    (h : Completion A l s t u v b i tr final) :
    (reference i).map Delivery.destination = tr.map ChildTrace.handler ∧
    FrontRun A l s.rip s t u ∧ RouteRun A l v ∧
    (∃ before, Returned s before final ∧ final.mem = before.mem) ∧
    (reference i = none → final.mem = v.mem) := by
  cases h with
  | drop r =>
    refine ⟨by rw [r.bad]; rfl,r.front,r.route,⟨_,r.abi,?_⟩,fun _ => r.memory⟩
    exact r.abi.memory
  | handle a g _ done =>
    refine ⟨?_,a.front,a.route,⟨_,done.abi,?_⟩,?_⟩
    · rw [a.selected,Option.map_some,Option.map_some,done.run.destination]
    · exact done.abi.memory
    · rw [a.selected]
      simp

theorem RouteAccess.finish (h : RouteAccess A s t u a env tick)
    (copies : CopiedPacket l b i f g s t u xs ys)
    (path : Routed a env tick events v) : ∃ tr final, Completion A l s t u v b i tr final := by
  cases selected : reference i with
  | none => exact ⟨_,_,.drop (h.discard copies path selected)⟩
  | some msg =>
    have arrival := h.arrive copies path selected
    obtain ⟨client,station⟩ := h.station path arrival
    obtain ⟨_,_,done⟩ := station.complete
    exact ⟨_,_,.handle arrival client station done⟩

theorem RouteAccess.complete (h : RouteAccess A s t u a env tick)
    (copies : CopiedPacket l b i f g s t u xs ys) :
    ∃ events v tr final, Routed a env tick events v ∧ Completion A l s t u v b i tr final := by
  obtain ⟨v,_,events,path,_⟩ := h.next.pair h.next
  obtain ⟨tr,final,done⟩ := h.finish copies path
  exact ⟨events,v,tr,final,path,done⟩

end Discv5.OnDatagram.X86_64
