import ImportedProofs.Secp256k1Sign.DatagramStationARM64
import ImportedProofs.Secp256k1Sign.DatagramComposeARM64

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


/-- These are the native steps and entry facts preceding a handler. -/
structure Arrived (l : LinkLayout) (s t u v : Arm64.State) (b : Buffers) (i : Input)
    (msg : Delivery) : Prop where
  selected : reference i = some msg
  front : FrontRun l s.pc s t u
  route : RouteRun l s.pc v
  call : LocalRun l s.pc (.call msg.destination.edge) (decideRoute l v)
  site : Entered l s.pc (s.sp-96) b i msg (dispatchTo l msg.destination (decideRoute l v))
  frame : ParentFrame l s (dispatchTo l msg.destination (decideRoute l v))

structure RouteAccess (s t u : Arm64.State)
    (a : Landing d l s.pc (s.sp-96) b i (toDecoder l u))
    (env : a.entry.call.Environment) (tick : Nat) : Prop where
  next : Continuation a env tick
  live : s.status = .Running
  read : BlockAccess u .decode
  code : (image l s.pc).CodeLoaded s.mem
  endpoint : TextApart l s.pc (b.scratch+32) 32
  packet : TextApart l s.pc (b.scratch+8104) i.packet.size
  text : ∀ j < (image l s.pc).code.length,
    Frozen a env ((image l s.pc).base + BitVec.ofNat 64 j)
  frame : ∀ j < 96, let q := s.sp-96+BitVec.ofNat 64 j
    OutsideCopies b id q ∧ Frozen a env q ∧ ∀ k < 24, q ≠ b.scratch+5472+BitVec.ofNat 64 k
  aligned : (s.sp-96) &&& 15#64 = 0#64
  leave : ∀ es v, Decoded a.entry env tick es v → reference i = none →
    ∀ j : Fin 12, v.mem.canRead (s.sp-96 + BitVec.ofNat 64 (8 * j.val)) 8 = true
  handlers : ∀ es v, Decoded a.entry env tick es v →
    ∀ msg, Arrived l s t u v b i msg →
      ∃ g : Service b i msg (dispatchTo l msg.destination (decideRoute l v)), ServiceAccess l s g

variable {msg : Delivery}

theorem RouteAccess.arrive (h : RouteAccess s t u a env tick)
    (copies : CopiedPacket l b i s t u xs ys)
    (path : Routed a env tick events v) (yes : reference i = some msg) :
    Arrived l s t u v b i msg := by
  obtain ⟨front,route,call,site,frame⟩ := path.handoff h.next copies yes h.live h.read h.code
    h.endpoint h.packet h.text h.frame
  exact ⟨yes,front,route,call,site,frame⟩

theorem RouteAccess.station (h : RouteAccess s t u a env tick)
    (path : Routed a env tick events v) (r : Arrived l s t u v b i msg) :
    ∃ g : Service b i msg (dispatchTo l msg.destination (decideRoute l v)), Station l s g := by
  obtain ⟨g,ok⟩ := h.handlers _ _ path.run _ r
  exact ⟨g,r.site,r.frame,ok⟩

structure Discarded (l : LinkLayout) (s t u v : Arm64.State) (i : Input) : Prop where
  bad : reference i = none
  front : FrontRun l s.pc s t u
  route : RouteRun l s.pc v
  exit : LocalRun l s.pc .exit (decideRoute l v)
  abi : RecordBuild.ARM64.Returned s (runDecoded (block l .exit) (decideRoute l v))
  memory : (runDecoded (block l .exit) (decideRoute l v)).mem = v.mem

theorem RouteAccess.discard (h : RouteAccess s t u a env tick)
    (copies : CopiedPacket l b i s t u xs ys)
    (path : Routed a env tick events v) (bad : reference i = none) :
    Discarded l s t u v i := by
  obtain ⟨front,route,exit,abi,mem⟩ := path.drop h.next copies bad h.live h.read h.code
    h.endpoint h.packet h.text (fun j hj => ⟨(h.frame j hj).1,(h.frame j hj).2.1⟩)
    h.aligned (h.leave _ _ path.run bad)
  exact ⟨bad,front,route,exit,abi,mem⟩

end Discv5.OnDatagram.ARM64
