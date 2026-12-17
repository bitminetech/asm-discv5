import ImportedProofs.Discv5RequestDispatch.Effect
import ImportedProofs.Discv5NodesPack.Retain

namespace Discv5.RequestDispatch
open SendMessage
open Arm64 (Memory)
open Crypto.Baseline (Region Address)
open PacketEncode (SameBytes Bytes)
open Layout (atOffset)
open NodesPack (after SlotValue)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

open Reply (footprint loan CallFrame)

variable {l : Layout} {i : Input} {code : Address → Prop} {m n t : Memory} {w : Wire}

structure Payload (l : Layout) (i : Input) (m : Memory) : Prop where
  data : Inputs m l i
  size : m.read64 l.scratch.base = BitVec.ofNat 64 l.scratch.bytes
  offset : m.read64 (l.actions.base+8) = 24

theorem Payload.before (h : Payload l i m) : Reply.Before m l i :=
  ⟨h.data.udp,h.data.queue,h.data.state,h.data.now,h.data.peer,h.data.source,h.data.random,
    h.data.slots,h.data.counter,h.data.key,h.size,h.offset⟩

theorem call_stable (g : Space l i code) (h : CallFrame l code m n) : Reply.Stable l m n := by
  apply Reply.stable g.valid
  intro q a _
  have d := g.data a
  exact h q d.1 d.2.2

theorem Payload.call (g : Space l i code) (ok : w.Valid) (data : Payload l (w.packet i) m)
    (h : CallFrame l code m n) : Payload l (w.packet i) n := by
  have frame := call_stable g h
  have sub : Within l.plaintext l.scratch := g.scratch_inside (by decide) (by decide)
  have plain : SameBytes m n l.plaintext := by
    refine ⟨sub.1,?_⟩
    intro q hit
    have a := g.data (.inr (.inl (sub.2 q hit)))
    exact h q a.1 a.2.2
  have msg := data.data.message
  have enc : Crypto.HMACSHA256.EncodedByteList n l.plaintext.base ⟨1304,l.messageOffset,(w.packet i).plaintext⟩ := by
    refine ⟨(plain.first (by change 8 ≤ 1304; decide)).trans msg.size,
      (plain.word 8 (by change 8+8 ≤ 1304; decide)).trans msg.offset,
      (plain.word 16 (by change 16+8 ≤ 1304; decide)).trans msg.count,?_⟩
    intro j
    have len := (w.assembled ok i).size
    have pos : j.val < (w.packet i).plaintext.size := j.isLt
    exact (plain.octet (l.messageOffset+j.val)
      (by rw [g.offset]; change 24+j.val < 1304; omega)).trans (msg.bytes j)
  obtain ⟨a,b,c⟩ := frame.ready (g.packet ok).valid data.before enc
  exact ⟨a,b,c⟩

structure Sent (l : Layout) (i : Input) (code : Address → Prop) (m n : Memory) : Prop where
  result : Functional l i m n
  commit : Accounted l i m n
  next : Core n l (after i)
  valid : l.Valid (after i)
  stable : SameBytes m n (requestTable l)
  counter : SameBytes m n (requestCounter l)
  epoch : SameBytes m n (sequence l)
  prefixBytes : SameBytes m n (workPrefix l)
  text : ∀ q, loan l code q → n.read8 q = m.read8 q

theorem sent (g : Space l i code) (data : Payload l i m) (out : Functional l i m n)
    (text : ∀ q, loan l code q → n.read8 q = m.read8 q)
    (kept : ∀ q, Retained l q → n.read8 q = m.read8 q) : Sent l i code m n := by
  have pre := NodesPack.Stable.prefixBytes kept g.valid
  obtain ⟨stable,count,seq⟩ := table_stable g.valid out
  exact ⟨out,account g.valid out,Core.after_send g.valid data.before out pre,
    NodesPack.valid_after g.valid out,stable,count,seq,pre,text⟩

theorem Sent.prepend (g : Space l i code) (out : Sent l i code n t) (frame : Reply.Stable l m n)
    (image : ∀ q, loan l code q → n.read8 q = m.read8 q) : Sent l i code m t := by
  have result := frame.result out.result
  obtain ⟨stable,count,seq⟩ := table_stable g.valid result
  exact ⟨result,account g.valid result,out.next,out.valid,stable,count,seq,
    frame.work.trans out.prefixBytes,fun q h => (out.text q h).trans (image q h)⟩

end Discv5.RequestDispatch
