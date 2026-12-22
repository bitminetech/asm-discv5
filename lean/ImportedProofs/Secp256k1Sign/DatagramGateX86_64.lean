import ImportedProofs.Secp256k1Sign.DatagramStationX86_64
import ImportedProofs.Secp256k1Sign.DatagramComposeX86_64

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


/-- These are the native steps and entry facts preceding a handler. -/
structure Arrived (A : Authority) (l : LinkLayout) (s t u v : X86.Cpu) (b : Buffers) (i : Input)
    (msg : Delivery) : Prop where
  selected : reference i = some msg
  front : FrontRun A l s.rip s t u
  route : RouteRun A l v
  call : CallRun A l s.rip msg.destination.edge (decideRoute l v)
  site : Entered l s.rip (s.regs.rsp-56) b i msg (dispatchTo l msg.destination (decideRoute l v))
  frame : ParentFrame A l s (dispatchTo l msg.destination (decideRoute l v))

structure RouteAccess (A : Authority) (s t u : X86.Cpu)
    (a : Landing d l s.rip (s.regs.rsp-64+8) b i (toDecoder l u))
    (env : a.entry.call.Environment) (tick : Nat) : Prop where
  next : Continuation a env tick
  front : FrontGrants A l s t u
  hit : canonical (target l s.rip .packetDecode) = true
  code : Installed l A.executable s.rip s
  endpoint : TextApart l s.rip (b.scratch+32) 32
  packet : TextApart l s.rip (b.scratch+8104) i.packet.size
  text : ∀ j < (bytes l).length, Frozen a env (s.rip + BitVec.ofNat 64 j)
  frame : ∀ j < 56, let q := savedBase s + BitVec.ofNat 64 j
    OutsideCopies b id q ∧ Frozen a env q ∧ ∀ k < 24, q ≠ b.scratch+5472+BitVec.ofNat 64 k
  targetOK : canonical (returnPC s) = true
  test : ∀ es v, Decoded a.entry env tick es v → DataGrants A (block l .status) v
  select : ∀ es v, Decoded a.entry env tick es v → reference i ≠ none →
    SelectGrants A l (execute (block l .status) v)
  push : Push A (s.regs.rsp-64+8)
  leave : ∀ es v, Decoded a.entry env tick es v → reference i = none →
    DataGrants A (block l .exit) (decideRoute l v)
  handlers : ∀ es v, Decoded a.entry env tick es v →
    ∀ msg, Arrived A l s t u v b i msg →
      ∃ g : Service b i msg (dispatchTo l msg.destination (decideRoute l v)), ServiceAccess A l s g

variable {msg : Delivery}

theorem RouteAccess.arrive (h : RouteAccess A s t u a env tick)
    (copies : CopiedPacket l b i f g s t u xs ys)
    (path : Routed a env tick events v) (yes : reference i = some msg) :
    Arrived A l s t u v b i msg := by
  obtain ⟨front,route,call,site,frame⟩ := path.handoff h.next copies yes h.front h.hit h.code
    h.endpoint h.packet h.text h.frame (h.test _ _ path.run)
    (h.select _ _ path.run (by rw [yes]; simp)) h.push
  exact ⟨yes,front,route,call,site,frame⟩

theorem RouteAccess.station (h : RouteAccess A s t u a env tick)
    (path : Routed a env tick events v) (r : Arrived A l s t u v b i msg) :
    ∃ g : Service b i msg (dispatchTo l msg.destination (decideRoute l v)), Station A l s g := by
  obtain ⟨g,ok⟩ := h.handlers _ _ path.run _ r
  exact ⟨g,r.site,r.frame,ok⟩

structure Discarded (A : Authority) (l : LinkLayout) (s t u v : X86.Cpu) (i : Input) : Prop where
  bad : reference i = none
  front : FrontRun A l s.rip s t u
  route : RouteRun A l v
  exit : LocalRun A l .exit (decideRoute l v)
  abi : Returned s (decideRoute l v) (execute (block l .exit) (decideRoute l v))
  memory : (execute (block l .exit) (decideRoute l v)).mem = v.mem

theorem RouteAccess.discard (h : RouteAccess A s t u a env tick)
    (copies : CopiedPacket l b i f g s t u xs ys)
    (path : Routed a env tick events v) (bad : reference i = none) :
    Discarded A l s t u v i := by
  obtain ⟨front,route,exit,abi,mem⟩ := path.drop h.next copies bad h.front h.hit h.code
    h.endpoint h.packet h.text (fun j hj => ⟨(h.frame j hj).1,(h.frame j hj).2.1⟩)
    h.targetOK (h.test _ _ path.run) (h.leave _ _ path.run bad)
  exact ⟨bad,front,route,exit,abi,mem⟩

end Discv5.OnDatagram.X86_64
