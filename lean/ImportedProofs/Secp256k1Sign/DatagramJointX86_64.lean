import ImportedProofs.Secp256k1Sign.DatagramRecordX86_64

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

variable {j : Input} {B : Authority} {f' g' : Grants} {s' : X86.Cpu}
  {q : Ticket A l d b i f g s} {w : Ticket B l d b j f' g' s'}

variable {a : Through q} {c : Through w}
  {es fs : Option ChildTrace} {y z : X86.Cpu}

theorem Coupled.logs (h : Coupled a c es fs y z) :
    ∃ rest, Logged a es y rest ∧ Logged c fs z rest := by
  cases h with
  | drop left right => exact ⟨_,.drop left,.drop right⟩
  | handle left right g h one two run run' _ _ tail =>
    have eq := congrArg (fun p : List Crypto.X86_64.Event × List Crypto.X86_64.Event => p.1 ++ p.2) tail
    refine ⟨_,.handle left g one run,?_⟩
    unfold exitTrace
    dsimp only at eq
    rw [eq]
    exact .handle right h two run'

/-- Events of the caller, both moves and the decoder. Handler events are
    related separately by the child policy in Coupled. -/
def Through.trace (a : Through q) (rest : List Crypto.X86_64.Event) :=
  (a.localEvents,a.xs,a.ys,a.events,rest)

theorem Aligned.trace (h : Aligned a c) (rest : List Crypto.X86_64.Event) :
    a.trace rest = c.trace rest := by
  unfold Through.trace Through.localEvents entryTrace dispatchTrace
  rw [h.front,h.route,h.last,h.endpoint,h.packet,h.decode]

theorem Ticket.joint (q : Ticket A l d b i f g s) (w : Ticket B l d b j f' g' s') (h : Comparable q w) :
    ∃ (a : Journey q) (c : Journey w) (rest : List Crypto.X86_64.Event), Twin a c ∧
      Logged a.through a.child a.final rest ∧
      Logged c.through c.child c.final rest ∧
      a.through.trace rest = c.through.trace rest := by
  obtain ⟨a,c,both⟩ := q.pair w h
  obtain ⟨rest,left,right⟩ := both.after.logs
  exact ⟨a,c,rest,both,left,right,both.before.trace rest⟩

end Discv5.OnDatagram.X86_64
