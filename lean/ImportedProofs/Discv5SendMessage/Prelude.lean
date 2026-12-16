import ImportedProofs.Discv5SendMessage.Borrowed

namespace Discv5.SendMessage
open Crypto.Baseline (Address Region)
open Arm64 (Memory)
open PacketEncode (SameBytes Bytes)
open Layout (atOffset)

variable {l : Layout} {i : Input} {r m n t : Memory} {code : Address → Prop} {x : Word}

structure Header (l : Layout) (i : Input) (m : Memory) : Prop where
  flag : m.read64 (l.header.base+32) = 0
  iv : Bytes m l.iv.base (draw i i.start 16).toList
  source : Bytes m l.outgoingId.base i.localId.toList

structure Front (l : Layout) (i : Input) (r m : Memory) : Prop where
  header : Header l i m
  borrowed : Borrowed l r m
  plain : SameBytes r m l.plaintext
  generated : Generated l r m (i.start+1)
  next : Generator m l i (i.start+1)

theorem Generated.follow (v : l.Valid i) (g : Generated l m n x)
    (same : SameBytes n t l.stateArea) : Generated l m t x :=
  ⟨((same.inside (d := l.cursor) (Layout.cursor_inside v)).first (Nat.le_refl 8)).trans g.cursor,
    fun q h c => (same.byte q h).trans (g.other q h c)⟩

theorem slot_kept {k : Nat} (stable : SameBytes r m (l.slot k))
    (table : SameSlot (tableSlot r (l.slot k).base) (i.sessions k).slot) :
    SameSlot (tableSlot m (l.slot k).base) (i.sessions k).slot := by
  have room : (l.slot k).bytes = 112 := rfl
  refine ⟨(stable.word 64 (by omega)).trans table.marker,?_,?_⟩
  · intro a inside
    exact (stable.octet a (by omega)).trans (table.id a inside)
  · intro a inside
    have byte := stable.octet (32+a) (by omega)
    rw [BitVec.ofNat_add,← BitVec.add_assoc] at byte
    exact byte.trans (table.endpoint a inside)

theorem Front.lookup (v : l.Valid i) (initial : Inputs r l i) (front : Front l i r m) :
    Lookup m l i := by
  obtain ⟨queue,dst,state,_⟩ := front.borrowed.inputs v initial
  refine ⟨state,dst,field_endpoint queue,?_⟩
  intro k bound
  exact slot_kept ((front.generated.sessions v).inside (d := l.slot k) (Layout.slot_inside v bound))
    (initial.slots k bound)

theorem Front.counter (v : l.Valid i) (initial : Inputs r l i) (front : Front l i r m)
    {k : Nat} (hit : selected i = some k) :
    m.read64 ((l.slot k).base+104) = (i.sessions k).counter := by
  have bound := selected_bound hit
  have stable := (front.generated.sessions v).inside (d := l.slot k) (Layout.slot_inside v bound)
  exact (stable.word 104 (Nat.le_refl 112)).trans (initial.counter k bound)

theorem source_ready (v : l.Valid i) (initial : Inputs r l i)
    (flag : ScratchOnly l r m 1232 8) (iv : DrawEffect l i code m n .iv i.start) :
    Bytes n l.sourceId.base i.localId.toList := by
  have size : l.stateArea.bytes = 245392 := rfl
  have area : Within l.sourceId l.stateArea := offset_within v.state.1 (by omega) (by decide)
  have free : l.cursor.Disjoint l.sourceId :=
    disjoint_flip (offsets_apart v.state.1 (by decide) (by omega) (by decide) (by decide))
  have stable := (Generated.of_same flag.state iv.generated).unchanged area free
  exact stable.initial_bytes (by change i.localId.toList.length ≤ 32; simp) initial.source

theorem flag_addr (l : Layout) : l.header.base+32 = (atOffset l.scratch 1232 8).base := by
  change l.scratch.base+1200#64+32#64 = _
  rw [BitVec.add_assoc]
  rfl

theorem front_ready (v : l.Valid i) (flag : ScratchOnly l r m 1232 8)
    (zero : m.read64 (l.header.base+32) = 0)
    (iv : DrawEffect l i code m n .iv i.start)
    (copy : ScratchOnly l n t 1240 32) (src : Bytes t l.outgoingId.base i.localId.toList) :
    Front l i r t := by
  have first := flag.borrowed v (by decide) (by decide) (by decide)
  have last := copy.borrowed v (by decide) (by decide) (by decide)
  have keep : SameBytes n t l.iv :=
    copy.scratch.keeps v (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨⟨?_,keep.initial_bytes (by change (draw i _ 16).toList.length ≤ 16; simp) iv.bytes,src⟩,
    first.trans ((iv.borrowed v).trans last),?_,
    (Generated.of_same flag.state iv.generated).follow v copy.state,
    generator_preserved v iv.next copy.state⟩
  · have a : SameBytes m n (atOffset l.scratch 1232 8) :=
      (iv.scratch v).keeps v (by decide) (by decide) (by decide) (by decide) (by decide)
    have b : SameBytes n t (atOffset l.scratch 1232 8) :=
      copy.scratch.keeps v (by decide) (by decide) (by decide) (by decide) (by decide)
    rw [flag_addr] at zero ⊢
    exact ((a.trans b).first (Nat.le_refl 8)).trans zero
  · have a : SameBytes r m l.plaintext :=
      flag.scratch.keeps v (by decide) (by decide) (by decide) (by decide) (by decide)
    have b : SameBytes m n l.plaintext :=
      (iv.scratch v).keeps v (by decide) (by decide) (by decide) (by decide) (by decide)
    have c : SameBytes n t l.plaintext :=
      copy.scratch.keeps v (by decide) (by decide) (by decide) (by decide) (by decide)
    exact a.trans (b.trans c)

end Discv5.SendMessage
