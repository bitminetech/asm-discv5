import ImportedProofs.Secp256k1Sign.DatagramInsideX86_64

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

variable {q : Ticket A l d b i f g s}


open Crypto.Baseline (CallAccess)
open Discv5.PacketDecode.X86_64 (decodeBudget)
open Discv5.Copy.X86_64 (Granted)

structure Checks (a : Through q) : Prop where
  first : ∀ e ∈ a.xs, Granted f (toEndpoint l s) e
  second : ∀ e ∈ a.ys, Granted g (toPayload l (normalized a.t)) e
  budgeted : a.events.length ≤ decodeBudget i.inbound
  access : ∀ e ∈ a.events, CallAccess a.front.landing.entry.call.scope (e.accesses d)
  stable : ∀ addr, a.front.landing.entry.call.scope.protected addr →
    ¬a.front.landing.entry.call.scope.exclusive addr →
    a.v.mem.read addr = (toDecoder l a.u).mem.read addr

theorem Through.checks (a : Through q) : Checks a := by
  have h := a.front.copies
  have next := h.start.prepare h.first h.entry
  obtain ⟨_,_,_,_,_,first⟩ := h.start.first.result h.first
  obtain ⟨_,_,_,_,_,second⟩ := next.next.result h.second
  have ran := a.decode.run.ran
  have rights := a.front.landing.entry.entry.authorityScope
  refine ⟨first,second,a.decode.run.bounded,ran.authorized rights,?_⟩
  intro addr held shared
  exact ran.unwritten rights addr shared
    (fun tick cpu => (q.schedule a.u a.front.landing).keeps tick cpu addr held)

end Discv5.OnDatagram.X86_64
