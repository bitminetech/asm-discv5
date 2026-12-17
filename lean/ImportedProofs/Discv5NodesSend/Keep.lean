import ImportedProofs.Discv5NodesSend.Frame

namespace Discv5.NodesSend
open SendMessage
open Arm64 (Memory)
open Crypto.Baseline (Address)
open PacketEncode (SameBytes)
open Copy.ARM64 (readBytes readBytes_length)
set_option maxRecDepth 9000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
    {m n t u v w : Memory}

variable {a b : Id}

def Stored (m : Memory) (l : Layout) (bytes : Id) :=
  ∀ j (hj : j < bytes.length), m.read8 (atField l j) = bytes[j]

/-- Each encoder owns its output slice and the active child's stack only. -/
structure Appended (l : Layout) (code : Address → Prop) (a b : Id) (u v : Memory) : Prop where
  write : ∀ j (hj : j < b.length), v.read8 (atField l a.length + BitVec.ofNat 64 j) = b[j]
  outside : ∀ q, footprint l code q → ¬ nested l q → ¬ (chunk l a b).Contains q →
    v.read8 q = u.read8 q

theorem Appended.frame (g : Space l i r code) (h : Appended l code a b u v)
    (bound : a.length + b.length ≤ (response r).payload.length) : PartialFrame l code r u v :=
  fun q area stack miss => h.outside _ area stack fun hit => miss ((g.chunk_inside bound).2 q hit)

theorem CallFrame.stored (g : Space l i r code) (h : CallFrame l code u v)
    (bound : a.length ≤ (response r).payload.length) (data : Stored u l a) : Stored v l a := by
  intro j hj
  have hit := g.field_byte j (by omega)
  obtain ⟨f,_,s⟩ := g.data (.inr (.inl (g.inner.source.2 _ hit)))
  exact (h _ f s).trans (data j hj)

theorem Appended.stored (g : Space l i r code) (h : Appended l code a b u v)
    (bound : a.length + b.length ≤ (response r).payload.length) (data : Stored u l a) :
    Stored v l (a ++ b) := by
  intro j hj
  rw [List.length_append] at hj
  by_cases earlier : j < a.length
  · rw [List.getElem_append_left earlier]
    have hit := g.field_byte j (by omega)
    obtain ⟨f,_,st⟩ := g.data (.inr (.inl (g.inner.source.2 _ hit)))
    refine (h.outside (atField l j) f st ?_).trans (data j earlier)
    intro inside
    by_cases empty : b.length = 0
    · have sz : (chunk l a b).bytes = 0 := empty
      have hi := inside.2
      rw [sz] at hi
      have := inside.1
      omega
    have pos : (atField l a.length).toNat = (Reply.payload l).base.toNat + a.length :=
      offset_nat (r := Reply.fields l (response r)) g.inner.source.1 (off := a.length) (n := b.length) bound (by omega)
    have before : (atField l j).toNat = (Reply.payload l).base.toNat + j :=
      offset_nat (r := Reply.fields l (response r)) g.inner.source.1 (n := 1) (off := j) (by change j+1 ≤ (response r).payload.length; omega) (by decide)
    have le : (atField l a.length).toNat ≤ (atField l j).toNat := inside.1
    omega
  · have k : j - a.length < b.length := by omega
    rw [List.getElem_append_right (by omega)]
    have addr : atField l j = atField l a.length + BitVec.ofNat 64 (j-a.length) := by
      rw [atField,atField,BitVec.add_assoc,← BitVec.ofNat_add, Nat.add_sub_of_le (by omega)]
    rw [addr]
    exact h.write _ k

theorem PartialFrame.trans (x : PartialFrame l code r u v) (y : PartialFrame l code r v w) :
    PartialFrame l code r u w := fun q f a b => (y q f a b).trans (x q f a b)

theorem CallFrame.partial (x : CallFrame l code u v) : PartialFrame l code r u v :=
  fun q f a _ => x q f a

structure KeptBytes (l : Layout) (i : Input) (r : Request) (code : Address → Prop)
    (m n w : Memory) : Prop where
  stable : Reply.Stable l m w
  input : Reply.Before w l i
  fields : readBytes w (Reply.payload l).base (response r).payload.length = (response r).payload
  saved : SameBytes n w (outer l)
  image : ∀ q, code q → w.read8 q = m.read8 q
  retained : ∀ q, SendMessage.Retained l q → w.read8 q = m.read8 q

theorem retained (g : Space l i r code) (data : Reply.Before m l i)
    (save : SaveFrame l code m n) (same : PartialFrame l code r n w)
    (bytes : Stored w l (response r).payload) :
    KeptBytes l i r code m n w := by
  have preserved : Reply.Stable l m w := by
    apply protected_data g
    intro q d area st free
    exact (same _ area st free).trans (save _ area (g.data d).2.1)
  refine ⟨preserved,OnTalkReq.before g.inner.valid data preserved,?_,⟨g.outer_valid,?_⟩,?_,?_⟩
  · apply List.ext_getElem
    · rw [readBytes_length]
    intro j hj _
    rw [readBytes_length] at hj
    rw [Reply.read_index _ _ _ _ hj]
    exact bytes j hj
  · intro q hit
    obtain ⟨f,a,b⟩ := g.text (.inr hit)
    exact same q f a b
  · intro q hit
    obtain ⟨f,a,b⟩ := g.text (.inl hit)
    exact (same q f a b).trans (save q f (g.separate _ hit))
  · intro q h
    obtain ⟨f,a,b⟩ := g.data (.inr (.inl h.1))
    refine (same q f b ?_).trans (save q f a)
    intro hit
    have lo : (Reply.payload l).base.toNat ≤ q.toNat := hit.1
    have hi : q.toNat < (Reply.payload l).base.toNat + (response r).payload.length := hit.2
    have start := g.start
    have limit := g.inner.limit.2
    have safe := h.2
    omega

end Discv5.NodesSend
