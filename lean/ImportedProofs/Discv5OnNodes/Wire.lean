import Proofs.Discv5NodesRecordGuard
import Proofs.Discv5NodesRecordInitial
import Proofs.Discv5NodesRecordPayload
import ImportedProofs.Discv5OnNodes.Shield
import ImportedProofs.Discv5OnNodes.Grant

namespace Discv5.OnNodes
open Discv5.Baseline
open Arm64 (Memory)
open PacketEncode (SameBytes)
open NodesRecord (Layout Descriptor WireBytes Request RequestAt)
open EthLib.Serialization.Rlp (Item)

variable {l : Layout} {m n : Memory} {d : Descriptor l} {q : Request}

/-- A list carries the parser's bounded location proof. Bytes do not require
    a payload grant. The oversized path inspects just the tag and length. -/
structure Parsed (l : Layout) where
  item : Option (Descriptor l)
  bytes : item = none → ∃ b, l.descriptor = .bytes b

structure Fields (p : Parsed l) (m : Memory) : Prop where
  kind : m.read64 l.item.base = l.tag
  length : ∀ d, p.item = some d → m.read64 (l.item.base+16) = d.length
  offset : ∀ d, p.item = some d → d.wire.size ≤ 300 →
    m.read64 (l.item.base+8) = BitVec.ofNat 64 d.payload
  wire : ∀ d, p.item = some d → d.wire.size ≤ 300 → WireBytes d m.read8

def Stable (l : Layout) (m n : Memory) :=
  ∀ a, PreservedByte l a → n.read8 a = m.read8 a

def asRegion (r : Region) : Crypto.Baseline.Region := ⟨r.base,r.size⟩

theorem Stable.items (h : Stable l m n) (v : l.Valid) :
    SameBytes m n (asRegion l.items) :=
  ⟨(Layout.items_inside v).1,fun a hit => h a (descriptors_safe v hit)⟩

theorem Stable.ctx (h : Stable l m n) (v : l.Valid) :
    SameBytes m n (asRegion l.context) :=
  ⟨(Layout.context_inside v).1,fun a hit => h a (context_safe v hit)⟩

theorem Stable.request (h : Stable l m n) (v : l.Valid) :
    SameBytes m n (asRegion l.request) := by
  obtain ⟨inside,base,_⟩ := Layout.request_bounds v
  refine ⟨inside.1,?_⟩
  intro a hit
  have range : l.request.Contains a := hit
  rw [Region.Contains,base] at range
  have bound := v.requestBound
  have size : l.request.size = 152 := rfl
  exact h a (stable_state v (inside.2 a hit) (.inr (by omega)))

theorem Fields.preserve {p : Parsed l} (f : Fields p m) (v : l.Valid)
    (items : SameBytes m n (asRegion l.items))
    (wire : ∀ a, l.message.Contains a → n.read8 a = m.read8 a) : Fields p n := by
  have area : SameBytes m n (asRegion l.item) := items.inside (Layout.item_inside v)
  refine ⟨?_,fun d eq => (area.word 16 (by change 16+8 ≤ 32; decide)).trans (f.length d eq),
    fun d eq small => (area.word 8 (by change 8+8 ≤ 32; decide)).trans (f.offset d eq small),
    fun d eq small => (f.wire d eq small).preserve v wire⟩
  have word := area.word 0 (by change 0+8 ≤ 32; decide)
  simp only [asRegion,BitVec.add_zero] at word
  exact word.trans f.kind

theorem request_kept (v : l.Valid) (r : RequestAt l m.read8 q)
    (same : SameBytes m n (asRegion l.request)) : RequestAt l n.read8 q := by
  refine ⟨(congrArg BitVec.toNat (same.octet 136 (by change 136 < 152; decide))).trans r.count,
    r.distances.room,?_⟩
  intro j hj
  have room := r.distances.room
  have within := (NodesRecord.half_grant v (i := 0+j) (by omega)).1
  have pair : SameBytes m n (asRegion ⟨NodesRecord.distancePtr l (0+j),2⟩) :=
    same.inside within
  have lo : n.read8 (NodesRecord.distancePtr l (0+j)) = m.read8 (NodesRecord.distancePtr l (0+j)) := by
    simpa [asRegion] using pair.octet 0 (by change 0 < 2; decide)
  have hi : n.read8 (NodesRecord.distancePtr l (0+j)+1) =
      m.read8 (NodesRecord.distancePtr l (0+j)+1) := pair.octet 1 (by change 1 < 2; decide)
  rw [NodesRecord.half,lo,hi]
  exact r.distances.values j hj

end Discv5.OnNodes
