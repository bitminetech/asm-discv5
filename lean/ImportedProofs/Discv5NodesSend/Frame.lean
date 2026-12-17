import ImportedProofs.Discv5NodesSend.Space
import ImportedProofs.Discv5OnTalkReq.Frame

namespace Discv5.NodesSend
open SendMessage
open Arm64 (Memory)
open Crypto.Baseline (Address Region)
open PacketEncode (SameBytes)
open Copy.ARM64 (readBytes readBytes_length)
open Reply (read_index)
set_option maxRecDepth 9000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
    {m n t u v w : Memory} {q : Address}

structure Parsed (m : Memory) (l : Layout) (r : Request) : Prop where
  size : (m.read64 (l.scratch.base+72)).toNat = r.id.length
  bytes : readBytes m (l.scratch.base+64) r.id.length = r.id

def CallFrame (l : Layout) (code : Address → Prop) (m n : Memory) :=
  ∀ q, footprint l code q → ¬ nested l q → n.read8 q = m.read8 q

def PartialFrame (l : Layout) (code : Address → Prop) (r : Request) (m n : Memory) :=
  ∀ q, footprint l code q → ¬ nested l q → ¬ (Reply.fields l (response r)).Contains q →
    n.read8 q = m.read8 q

theorem parsed_kept (g : Space l i r code) (save : SaveFrame l code m n) (call : CallFrame l code n t)
    (h : Parsed m l r) : Parsed t l r := by
  have pre : Within (workPrefix l) l.scratch :=
    offset_within g.inner.valid.scratch.1 (by have := g.inner.valid.room; omega) (by decide)
  have same : SameBytes m t (workPrefix l) := by
    refine ⟨pre.1,?_⟩
    intro q hit
    obtain ⟨a,b,c⟩ := g.data (.inr (.inl (pre.2 q hit)))
    exact (call _ a c).trans (save _ a b)
  constructor
  · have eq := (work_field same (k := 72) (by decide)).first (Nat.le_refl 8)
    exact (congrArg BitVec.toNat eq).trans h.size
  · apply Eq.trans _ h.bytes
    apply List.ext_getElem
    · rw [readBytes_length,readBytes_length]
    intro j hj _
    rw [readBytes_length] at hj
    rw [read_index _ _ _ _ hj,read_index _ _ _ _ hj]
    have hit := work_field same (k := 64) (len := 8) (by decide)
    exact hit.octet j (by have := g.valid.idSize; change j < 8; omega)

open Reply (Before Stable)

theorem protected_data (g : Space l i r code) (same : ∀ q, Reply.Data l q → footprint l code q → ¬ nested l q →
      ¬ (Reply.fields l (response r)).Contains q → n.read8 q = m.read8 q) :
    Reply.Stable l m n := by
  have v := g.inner.valid
  have pre : Within (workPrefix l) l.scratch :=
    offset_within v.scratch.1 (by have := v.room; omega) (by decide)
  have keep (q) (d : Reply.Data l q) (away : ¬ (Reply.fields l (response r)).Contains q) :
      n.read8 q = m.read8 q :=
    same q d (g.data d).1 (g.data d).2.2 away
  refine ⟨⟨v.state.1,fun q hit => keep _ (.inl hit) (fun h =>
      v.stateScratch q ⟨hit,g.inner.source.2 _ h⟩)⟩,
    ⟨pre.1,fun q hit => keep _ (.inr (.inl (pre.2 _ hit))) ?_⟩,
    ⟨v.actions.1,fun q hit => keep _ (.inr (.inr hit)) (fun h =>
      v.scratchActions q ⟨g.inner.source.2 _ h,hit⟩)⟩⟩
  intro h
  have pos := g.start
  have top := hit.2
  simp only [workPrefix,Layout.atOffset,BitVec.add_zero] at top
  have bound : (Reply.payload l).base.toNat ≤ q.toNat := h.1
  omega

end Discv5.NodesSend
