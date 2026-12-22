import ImportedProofs.Secp256k1Sign.StepPacketFrontX86_64
import ImportedProofs.Secp256k1Sign.StepPacketChildX86_64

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


/-- Step's caller bytes must be disjoint from local writes and from
the exclusive regions granted to the decoder and the chosen handler. -/
structure StepLoan (q : Ticket A l d b i f g s) (W : BitVec 64 → Prop) : Prop where
  copies : ∀ p, W p → OutsideCopies b id p
  stack : ∀ p, W p → 48 ≤ (p - savedBase s).toNat
  push : ∀ p, W p → 8 ≤ (p - (s.regs.rsp - 64)).toNat
  reset : ∀ p, W p → ∀ k < 24, p ≠ b.scratch+5472+BitVec.ofNat 64 k
  decoder : ∀ a : Through q, ∀ p, W p →
    Frozen a.front.landing (q.schedule a.u a.front.landing) p
  service : ∀ a : Through q, ∀ msg, Arrived A l s a.t a.u a.v b i msg →
    ∃ g : Service b i msg (dispatchTo l msg.destination (decideRoute l a.v)),
      ServiceAccess A l s g ∧ g.stepLoan W

variable {W : BitVec 64 → Prop}

theorem StepLoan.decoded (h : StepLoan q W) (a : Through q) (p : BitVec 64) (hp : W p) :
    a.v.mem.read p = s.mem.read p := by
  have keep := a.decode.keep _ (h.decoder a p hp)
  exact keep.trans (a.front.copies.step_frame p (h.copies p hp) (h.stack p hp)
    (h.push p hp) q.hit)

theorem StepLoan.finish (h : StepLoan q W) (a : Through q) :
    ∃ tr final, Completion A l s a.t a.u a.v b i tr final ∧
      ∀ p, W p → final.mem.read p = s.mem.read p := by
  have rights := a.front.rights
  cases yes : reference i with
  | none =>
    have result := rights.discard a.front.copies a.decode yes
    refine ⟨_,_,.drop result,?_⟩
    rw [result.memory]
    exact h.decoded a
  | some msg =>
    have arrival := rights.arrive a.front.copies a.decode yes
    obtain ⟨g,access,free⟩ := h.service a msg arrival
    have station : Station A l s g := ⟨arrival.site,arrival.frame,access⟩
    obtain ⟨_,_,done⟩ := station.complete
    refine ⟨_,_,.handle arrival g station done,?_⟩
    intro p hp
    rw [done.memory,done.report.step_frame free p hp]
    obtain ⟨_,_,_,_,_,mem,_,_⟩ := a.decode.selected.called yes (rights.next.hit _)
    rw [mem,BitVec.add_sub_cancel,store64_outside _ _ _ _ (h.push p hp)]
    have body := a.decode.selected.mem
    rw [afterStatus,yes] at body
    rw [← byte_reader,body,reset_outside _ _ _ (h.reset p hp),byte_reader]
    exact h.decoded a p hp

end Discv5.OnDatagram.X86_64
