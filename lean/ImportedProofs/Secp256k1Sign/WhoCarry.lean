import ImportedProofs.Secp256k1Sign.WhoSign

namespace Discv5.OnWhoareyou

open Arm64 (Memory)
open Crypto.Baseline (Address Region)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open SendMessage (Within offset_within offsets_apart disjoint_flip Changes)
open SendMessage.Layout (atOffset)

set_option maxHeartbeats 1500000
set_option maxRecDepth 26000
attribute [local irreducible] publicKey ephemeral IDSign.reference DeriveKeys.reference

variable {i : Input} {j : Nat} {m n t a b : Memory} {p : Address} {stack : Region}
  {u : Vector UInt8 33}

def pointArea (i : Input) : Region := atOffset i.layout.scratch 13128 33

theorem off_stack (v : i.layout.Valid i.send) (sub : Within stack i.layout.stack)
    (h : held i p) : ¬stack.Contains p := by
  intro hit
  exact h.elim (fun a => v.stackState p ⟨sub.2 _ hit,a⟩)
    (fun a => v.stackScratch p ⟨sub.2 _ hit,a⟩)

theorem derive_frame {rc} (v : i.layout.Valid i.send) (sub : Within stack i.layout.stack)
    (h : DeriveKeys.Outcome (keyBuffers i j) stack m n rc) :
    Changes (held i) m n (keyBuffers i j).output.Contains :=
  fun q seen away => read8_of_cell q (h.outside q (off_stack v sub seen) (fun _ => away))

/-- The request and long-term key are read from the entry state. The
generator counter is the only state field written before signing. -/
def keyWrites (i : Input) (p : Address) :=
  i.layout.cursor.Contains p ∨ (Sample.key.region i).Contains p ∨ (pointArea i).Contains p

theorem key_frame (v : i.layout.Valid i.send) (sub : Within stack i.layout.stack)
    (start : ∀ p, held i p → m.read8 p = i.mem.read8 p)
    (draw : Sample.key.Effect i (held i) stack m n)
    (key : Changes (held i) n t (pointArea i).Contains) :
    Changes (held i) i.mem t (keyWrites i) ∧
    PacketEncode.Bytes t (i.layout.scratch.base + 13096) (ephemeral i).toList := by
  have room := v.room
  constructor
  · intro p seen apart
    have copy := key p seen (fun hit => apart (.inr (.inr hit)))
    exact copy.trans ((draw.frame p seen (not_or.mpr ⟨off_stack v sub seen,fun h =>
      apart (h.elim Or.inl (fun r => .inr (.inl r)))⟩)).trans (start p seen))
  · apply draw.ephemeral_bytes.1.transfer
    intro k hk
    have lt : k < 32 := by simpa only [Vector.length_toList] using hk
    have within := offset_within (off := 13096) (n := 32) v.scratch.1 (by omega) (by decide)
    have hit := caller_region_contains_offset _ within.1 k lt
    exact key _ (.inr (within.2 _ hit)) (fun h =>
      offsets_apart (off := 13096) (n := 32) (other := 13128) (size := 33)
        v.scratch.1 (by decide) (by omega) (by decide) (by decide) _ ⟨hit,h⟩)

private theorem state_kept (v : i.layout.Valid i.send)
    (key : Changes (held i) i.mem t (keyWrites i)) (inside : i.layout.stateArea.Contains p)
    (away : ¬i.layout.cursor.Contains p) : t.read8 p = i.mem.read8 p := by
  have room := v.room
  apply key _ (.inl inside)
  rintro (cursor|scalar|point)
  · exact away cursor
  · exact v.stateScratch _ ⟨inside,
      (offset_within (off := 13096) (n := 32) v.scratch.1 (by omega) (by decide)).2 _ scalar⟩
  · exact v.stateScratch _ ⟨inside,
      (offset_within (off := 13128) (n := 33) v.scratch.1 (by omega) (by decide)).2 _ point⟩

structure Ready (i : Input) (j : Nat) (u : Vector UInt8 33) (m : Memory) : Prop
    extends Ingredients i j m where
  key : PacketEncode.Bytes m i.layout.state (read i i.layout.state 32).toList
  point : PacketEncode.Bytes m (pointArea i).base u.toList

theorem prepare_data (v : i.layout.Valid i.send) (valid : i.Valid) (w : waiting i = some j)
    (key : Changes (held i) i.mem m (keyWrites i))
    (scalar : PacketEncode.Bytes m (i.layout.scratch.base + 13096) (ephemeral i).toList)
    (point : PacketEncode.Bytes m (pointArea i).base u.toList) :
    Ready i j u m := by
  have h := loan v w
  have room := v.room
  have bound := waiting_bound w
  have state : i.layout.stateArea.bytes = 245392 := rfl
  have slot := offset_within (off := 233136 + 152*j) (n := 152) v.state.1 (by omega) (by decide)
  have keep (p) (hit : (RequestDispatch.record i.layout j).Contains p) : m.read8 p = i.mem.read8 p :=
    state_kept v key (slot.2 _ hit) (fun bad =>
      offsets_apart (off := 144) (n := 8) (other := 233136+152*j) (size := 152)
        v.state.1 (by omega) (by omega) (by decide) (by decide) _ ⟨bad,hit⟩)
  refine ⟨⟨scalar,?_,?_,valid.core.source.transfer ?_,(valid.peer j w).peer.transfer ?_⟩,
    read_bytes (i := i) ?_,point⟩
  · intro k hk
    exact keep _ ((offset_within (off := 32) (n := 33) slot.1
      (by change 32+33 ≤ 152; decide) (by decide)).2 _ (caller_region_contains_offset _ h.peer.1 k hk))
  · intro k hk
    have hit := caller_region_contains_offset _ h.salt.1 k hk
    have seen := h.salt.2 _ hit
    apply key _ (.inr seen)
    rintro (cursor|dst|pub)
    · exact v.stateScratch _ ⟨(offset_within (off := 144) (n := 8)
        v.state.1 (by omega) (by decide)).2 _ cursor,seen⟩
    · exact offsets_apart (off := 688) (n := 63) (other := 13096) (size := 32)
        v.scratch.1 (by decide) (by omega) (by decide) (by decide) _ ⟨hit,dst⟩
    · exact offsets_apart (off := 688) (n := 63) (other := 13128) (size := 33)
        v.scratch.1 (by decide) (by omega) (by decide) (by decide) _ ⟨hit,pub⟩
  · intro k hk
    have hit := caller_region_contains_offset _ h.src.1 k (by simpa only [Vector.length_toList] using hk)
    exact state_kept v key (h.src.2 _ hit) (fun bad =>
      offsets_apart (off := 72) (n := 32) (other := 144) (size := 8)
        v.state.1 (by decide) (by omega) (by decide) (by decide) _ ⟨hit,bad⟩)
  · intro k hk
    exact keep _ (caller_region_contains_offset _ slot.1 k
      (by change k < 152; rw [Vector.length_toList] at hk; omega))
  · intro k hk
    have sub := offset_within (off := 0) (n := 32) v.state.1 (by omega) (by decide)
    have hit := caller_region_contains_offset _ sub.1 k hk
    have eq := state_kept v key (sub.2 _ hit) (fun bad =>
      offsets_apart (off := 0) (n := 32) (other := 144) (size := 8)
        v.state.1 (by decide) (by omega) (by decide) (by decide) _ ⟨hit,bad⟩)
    simpa only [atOffset,SendMessage.Layout.stateArea,BitVec.ofNat_eq_ofNat,BitVec.add_zero] using eq

theorem Ready.derive (h : Ready i j u m) (v : i.layout.Valid i.send)
    (w : waiting i = some j) (left : Move i m n (localArea i) i.layout.sourceId.base)
    (right : Move i n t (remoteArea i) (request i j)) :
    Material i j t :=
  concatenate v w h.toIngredients left right

theorem Ready.sign (h : Ready i j u m) (v : i.layout.Valid i.send)
    (w : waiting i = some j) (left : Move i m n (localArea i) i.layout.sourceId.base)
    (right : Move i n t (remoteArea i) (request i j))
    (derive : Changes (held i) t a (keyBuffers i j).output.Contains) :
    SignData i j u a := by
  have room := v.room
  have info := loan v w
  let part := atOffset i.layout.scratch 11016 2080
  have between : Within part i.layout.scratch :=
    offset_within (off := 11016) (n := 2080) v.scratch.1 (by omega) (by decide)
  have sub {off len : Nat} (lo : 11016 ≤ off) (hi : off+len ≤ 13096) (pos : 0 < len) :
      Within (atOffset i.layout.scratch off len) part := by
    have low := SendMessage.offset_nat (off := 11016) (n := 2080) v.scratch.1 (by omega) (by decide)
    have high := SendMessage.offset_nat (off := off) (n := len) v.scratch.1 (by omega) pos
    have count : part.bytes = 2080 := rfl
    have size : (atOffset i.layout.scratch off len).bytes = len := rfl
    refine ⟨(offset_within v.scratch.1 (by omega) pos).1,?_⟩
    intro q mem
    change part.base.toNat = i.layout.scratch.base.toNat + 11016 at low
    unfold Region.Contains at *
    omega
  have front : Changes (held i) m n part.Contains :=
    left.rest.widen (sub (off := 11016) (len := 32) (by decide) (by decide) (by decide)).2
  have middle : Changes (held i) n t part.Contains :=
    right.rest.widen (sub (off := 11048) (len := 32) (by decide) (by decide) (by decide)).2
  have last : Changes (held i) t a part.Contains :=
    derive.widen (sub (off := 13064) (len := 32) (by decide) (by decide) (by decide)).2
  have same := (front.trans middle).trans last
  have state (q) (inside : i.layout.stateArea.Contains q) : a.read8 q = m.read8 q :=
    same q (.inl inside) (fun hit => v.stateScratch q ⟨inside,between.2 _ hit⟩)
  refine ⟨h.key.transfer ?_,(read_bytes (i := i) h.challenge).transfer ?_,
    h.point.transfer ?_,h.remoteId.transfer ?_⟩
  · intro b hb
    apply state
    apply caller_region_contains_offset _ v.state.1
    change b < 245392
    rw [Vector.length_toList] at hb
    omega
  · intro b hb
    have lt : b < 63 := by simpa only [Vector.length_toList] using hb
    have hit := caller_region_contains_offset _ info.salt.1 b lt
    exact same _ (.inr (info.salt.2 _ hit)) (fun bad =>
      offsets_apart (off := 688) (n := 63) (other := 11016) (size := 2080)
        v.scratch.1 (by decide) (by omega) (by decide) (by decide) _ ⟨hit,bad⟩)
  · intro b hb
    have lt : b < 33 := by simpa only [Vector.length_toList] using hb
    have inside := offset_within (off := 13128) (n := 33) v.scratch.1 (by omega) (by decide)
    have hit := caller_region_contains_offset _ inside.1 b lt
    exact same _ (.inr (inside.2 _ hit)) (fun bad =>
      offsets_apart (off := 11016) (n := 2080) (other := 13128) (size := 33)
        v.scratch.1 (by decide) (by omega) (by decide) (by decide) _ ⟨bad,hit⟩)
  · intro b hb
    exact state _ (info.remote.2 _ (caller_region_contains_offset _ info.remote.1 b
      (by simpa only [Vector.length_toList] using hb)))

end Discv5.OnWhoareyou
