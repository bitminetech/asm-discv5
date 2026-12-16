import ImportedProofs.Discv5OnPing.Keep
import ImportedProofs.Discv5OnPing.Incoming

namespace Discv5.OnPing
open SendMessage (Layout Input Word Within offset_within work_field)
open Crypto.Baseline (Address Region)
open Copy.ARM64 (readBytes readBytes_length)
open PacketEncode (SameBytes)
open Arm64 (Memory)

def sender (l : Layout) := l.scratch.base+32#64

structure Source (m : Memory) (l : Layout) (r : Request) : Prop where
  sequence : m.read64 (l.state+104#64) = r.sequence
  port : m.read64 (sender l) = r.portWord
  family : m.read64 (sender l+8#64) = r.family
  ip : readBytes m (sender l+16#64) r.address.length = r.address

variable {l : Layout} {i : Input} {m n t u : Memory} {r : Request} {code : Address → Prop}

theorem Source.keep (h : Source m l r) (stable : Reply.Stable l m n) : Source n l r := by
  have p := work_field stable.work (k := 32) (len := 32) (by decide)
  have bytes : SameBytes m n ⟨sender l+16#64,16⟩ :=
    p.slice (off := 16) (len := 16) (show 16+16 ≤ 32 by decide)
  refine ⟨(stable.state.word 104 (show 104+8 ≤ 245392 by decide)).trans h.sequence,
    (p.first (show 8 ≤ 32 by decide)).trans h.port,(p.word 8 (show 8+8 ≤ 32 by decide)).trans h.family,?_⟩
  apply Eq.trans _ h.ip
  apply List.ext_getElem
  · rw [readBytes_length,readBytes_length]
  intro j hj _
  rw [readBytes_length,address_length] at hj
  have hit : j < r.address.length := by rw [address_length]; exact hj
  rw [Reply.read_index _ _ _ _ hit,Reply.read_index _ _ _ _ hit]
  exact bytes.octet j (by change j < 16; split at hj <;> omega)

theorem scratch_kept (g : Space l i r code) (save : SaveFrame l code m n) (call : CallFrame l code n t) :
    SameBytes m t l.scratch := by
  refine ⟨g.inner.valid.scratch.1,?_⟩
  intro q hit
  obtain ⟨f,a,b⟩ := g.data (.inr (.inl hit))
  exact (call _ f b).trans (save _ f a)

theorem stable (g : Space l i r code) (save : SaveFrame l code m n) (same : PartialFrame l code r n t) :
    Reply.Stable l m t := by
  apply protected_data g
  intro q d f st free
  exact (same _ f st free).trans (save _ f (g.data d).2.1)

theorem CallFrame.trans (x : CallFrame l code n t) (y : CallFrame l code t u) :
    CallFrame l code n u := fun q f a => (y q f a).trans (x q f a)

theorem CallFrame.saved (g : Space l i r code) (x : CallFrame l code n t) :
    SameBytes n t (outer l) := by
  refine ⟨g.outer_valid,?_⟩
  intro q h
  obtain ⟨f,a,_⟩ := g.text (.inr h)
  exact x q f a

theorem CallFrame.image (g : Space l i r code) (save : SaveFrame l code m n) (x : CallFrame l code n t)
    (q : Address) (hit : code q) : t.read8 q = m.read8 q := by
  obtain ⟨f,a,_⟩ := g.text (.inl hit)
  exact (x q f a).trans (save q f (g.separate _ hit))

end Discv5.OnPing
