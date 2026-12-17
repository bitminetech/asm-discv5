import ImportedProofs.Discv5Reply.Space

namespace Discv5.Reply
open SendMessage
open Arm64 (Memory)
open Crypto.Baseline (Address Region)
open PacketEncode (SameBytes)
open Copy.ARM64 (readBytes readBytes_length)

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
    {m n t u v : Memory} {q : Address}

def Data (l : Layout) (q : Address) :=
  l.stateArea.Contains q ∨ l.scratch.Contains q ∨ l.actions.Contains q

def PartialFrame (l : Layout) (code : Address → Prop) (m n : Memory) :=
  ∀ q, footprint l code q → ¬ l.stack.Contains q → ¬ l.plaintext.Contains q →
    n.read8 q = m.read8 q

def CallFrame (l : Layout) (code : Address → Prop) (m n : Memory) :=
  ∀ q, footprint l code q → ¬ l.stack.Contains q → n.read8 q = m.read8 q

def SaveFrame (l : Layout) (code : Address → Prop) (m n : Memory) :=
  ∀ q, footprint l code q → ¬ (upper l).Contains q → n.read8 q = m.read8 q

theorem Space.data (g : Space l i r code) (d : Data l q) :
    footprint l code q ∧ ¬ (upper l).Contains q ∧ ¬ l.stack.Contains q := by
  refine ⟨.inr (.inr (.inr d)),fun h => ?_,fun h => ?_⟩
  · have t := g.frame q h
    exact d.elim t.1 (fun e => e.elim t.2.1 t.2.2)
  · exact d.elim (fun e => g.valid.stackState q ⟨h,e⟩) (fun e => e.elim
      (fun a => g.valid.stackScratch q ⟨h,a⟩) (fun a => g.valid.stackActions q ⟨h,a⟩))

theorem Space.preserved (g : Space l i r code) (e : loan l code q) :
    footprint l code q ∧ ¬ l.stack.Contains q ∧ ¬ l.plaintext.Contains q := by
  have outside := g.separate _ e
  exact ⟨e.elim Or.inl (fun x => .inr (.inl x)),fun x => outside (.inl x),
    fun x => outside (.inr (.inr (.inl (g.destination.2 q x))))⟩

theorem payload_kept (g : Space l i r code) (save : SaveFrame l code m n) (call : CallFrame l code n t)
    (input : readBytes m (payload l).base r.payload.length = r.payload) :
    readBytes t (payload l).base r.payload.length = r.payload := by
  apply Eq.trans _ input
  apply List.ext_getElem
  · rw [readBytes_length,readBytes_length]
  intro j h _
  rw [readBytes_length] at h
  rw [read_index _ _ _ _ h,read_index _ _ _ _ h]
  have inside : (fields l r).Contains ((payload l).base + BitVec.ofNat 64 j) :=
    Crypto.ARM64.Imported.caller_region_contains_offset _ g.source.1 j h
  obtain ⟨loc,a,b⟩ := g.data (.inr (.inl (g.source.2 _ inside)))
  exact (call _ loc b).trans (save _ loc a)

structure Retained (l : Layout) (code : Address → Prop) (i : Input)
    (m n v : Memory) : Prop where
  stable : Reply.Stable l m v
  message : Crypto.HMACSHA256.EncodedByteList v l.plaintext.base ⟨1304,l.messageOffset,i.plaintext⟩
  saved : SameBytes n v (upper l)
  image : ∀ q, code q → v.read8 q = m.read8 q
  retained : ∀ q, SendMessage.Retained l q → v.read8 q = m.read8 q

theorem retained (g : Space l i r code) (save : SaveFrame l code m n) (first : CallFrame l code n t)
    (finish : PartialFrame l code t u) (second : CallFrame l code u v)
    (msg : Crypto.HMACSHA256.EncodedByteList u l.plaintext.base ⟨1304,l.messageOffset,i.plaintext⟩) :
    Retained l code i m n v := by
  have same (q : Address) (f : footprint l code q) (b : ¬ l.stack.Contains q)
      (a : ¬ l.plaintext.Contains q) : v.read8 q = n.read8 q :=
    (second q f b).trans ((finish q f b a).trans (first q f b))
  have plain : SameBytes u v l.plaintext := by
    refine ⟨g.destination.1,?_⟩
    intro q hit
    obtain ⟨f,_,b⟩ := g.data (.inr (.inl (g.destination.2 q hit)))
    exact second q f b
  refine ⟨stable g.valid ?_,?_,⟨g.upper_valid,?_⟩,?_,?_⟩
  · intro q d free
    obtain ⟨f,a,b⟩ := g.data d
    exact (same q f b free).trans (save _ f a)
  · refine ⟨(plain.first (by change 8 ≤ 1304; decide)).trans msg.size,
      (plain.word 8 (by change 8+8 ≤ 1304; decide)).trans msg.offset,
      (plain.word 16 (by change 16+8 ≤ 1304; decide)).trans msg.count,?_⟩
    intro j
    have len := g.content.size
    have pos : j.val < i.plaintext.size := j.isLt
    exact (plain.octet (l.messageOffset+j.val) (by rw [g.offset]; change 24+j.val < 1304; omega)).trans
      (msg.bytes j)
  · intro q hit
    obtain ⟨f,a,b⟩ := g.preserved (.inr hit)
    exact same _ f a b
  · intro q hit
    obtain ⟨f,a,b⟩ := g.preserved (.inl hit)
    exact (same q f a b).trans (save q f (g.text q hit).1)
  · intro q h
    obtain ⟨f,a,b⟩ := g.data (.inr (.inl h.1))
    exact (same q f b fun hit => outside_retained g.valid (off := 5472) (size := 1304)
      (by decide) (by decide) hit h).trans (save q f a)

theorem Stable.result (frame : Reply.Stable l m n) (out : Functional l i n t) :
    Functional l i m t :=
  ⟨out.nonce,⟨out.state.cursor,out.state.updated,
    fun q h c e => (out.state.other q h c e).trans (frame.state.byte q h)⟩,
    queue_preserved frame.actions out.actions⟩

end Discv5.Reply
