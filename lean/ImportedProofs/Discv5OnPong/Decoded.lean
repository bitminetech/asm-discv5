import ImportedProofs.Discv5OnPong.Query

namespace Discv5.OnPong
open RequestDispatch
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords)
open SendMessage (Word Layout)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

open SendMessage (Within offset_within offsets_apart offset_nat workPrefix)
open SendMessage.Layout (atOffset)
open Crypto.Baseline (Address Region)
open PacketEncode (SameBytes)
open Arm64 (Memory)
open NodesSend (selectorAt)

variable {l : Layout} {i : Input} {d : SendMessage.Input} {m n t : Memory}
  {q : Word} {k j : Nat}

open Reference.MsgField (EncodedTail recordAddress)
open Copy.ARM64 (readBytes readBytes_length)

variable {a : Query} {x : Item}

def itemsArea (l : Layout) := atOffset l.scratch 23776 (24+32*1280)
def hdr (l : Layout) := atOffset l.scratch 23776 24
def records (l : Layout) (a : Query) : Region := ⟨origin l a,32*(shape a).records⟩
def location (l : Layout) (a : Query) (j : Nat) := recordAddress (origin l a) j
def counts (l : Layout) (a : Query) (m : Memory) (j : Nat) := m.read64 (location l a j+24#64)
def start (m : Memory) (q : Word) := m.read64 (q+8#64)
def width (m : Memory) (q : Word) := m.read64 (q+16#64)
def addr (l : Layout) (m : Memory) (q : Word) := l.scratch.base+9408#64+start m q
def payload (l : Layout) (m : Memory) (q : Word) := readBytes m (addr l m q) (width m q).toNat

def Short (m : Memory) (q : Word) :=
  m.read64 q = 1#64 ∧ (width m q).toNat ≤ 16 ∧ 0 < (width m q).toNat

structure Describes (l : Layout) (m : Memory) (q : Word) (x : Item) : Prop where
  kind : m.read64 q = (describe x).kind
  size : m.read64 q = 1#64 → width m q = (describe x).length
  extent : Short m q → (start m q).toNat + (width m q).toNat ≤ 1280
  bytes : Short m q → payload l m q = (describe x).payload

/-- The caller supplies the decoded preorder table in its own bounded
    StepScratch area. Only roots inspected by the handler need descriptors.
    A nested list is not a scalar and its payload fields are unrestricted. -/
structure Decoded (m : Memory) (l : Layout) (a : Query) : Prop where
  valid : (shape a).Valid
  offset : m.read64 (header l+8#64) = a.offset
  low : 24 ≤ a.offset.toNat
  aligned : a.offset.toNat % 8 = 0
  fits : a.offset.toNat + 32*(shape a).records ≤ (m.read64 (header l)).toNat
  capacity : (m.read64 (header l)).toNat ≤ 24 + 32*1280
  count : m.read64 (header l+16#64) = BitVec.ofNat 64 (shape a).records
  list : m.read64 (origin l a) = 2#64
  root : counts l a m 0 = BitVec.ofNat 64 (shape a).records
  widths : EncodedTail (counts l a m) 1 (shape a).childSpans
  child : ∀ r : Word, ∀ x, a.children[r.toNat]? = some x →
    (describe x).payload.length ≤ 1280 ∧ Describes l m (field l a r) x

variable {r : Word}

theorem field_hit (l : Layout) (hit : a.children[r.toNat]? = some x) :
    field l a r = location l a (first a r) := by
  simp [field,Reference.MsgField.ethlibAddress,hit,location,first]

theorem field_missing (l : Layout) (miss : a.children[r.toNat]? = none) :
    field l a r = 0 := by simp [field,Reference.MsgField.ethlibAddress,miss]

theorem first_bounds (hit : a.children[r.toNat]? = some x) :
    first a r < (shape a).records := by
  have pos : 0 < subtreeRecords x := by cases x <;> simp [subtreeRecords]
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp hit
  have parts := congrArg (fun xs : List Item => (xs.map subtreeRecords).sum)
    (List.take_append_drop r.toNat a.children)
  rw [List.drop_eq_getElem_cons lt,eq] at parts
  simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons] at parts
  change 1 + ((a.children.take r.toNat).map subtreeRecords).sum <
    1 + (a.children.map subtreeRecords).sum
  omega

theorem header_in (v : l.Valid d) : Within (hdr l) l.scratch :=
  offset_within v.scratch.1 (by have := v.room; omega) (by decide)

theorem table_in (v : l.Valid d) : Within (itemsArea l) l.scratch :=
  offset_within v.scratch.1 (by have := v.room; omega) (by decide)

theorem scratch_size (v : l.Valid d) :
    l.scratch.base.toNat + 23776 + 24 + 32*1280 ≤ 2^64 := by
  have room := v.room
  have top := v.scratch.1
  unfold Region.Valid at top
  omega

theorem records_pos (a : Query) : 0 < (shape a).records := by
  unfold Reference.MsgField.Layout.records
  omega

theorem records_eq (l : Layout) (a : Query) :
    records l a = atOffset (itemsArea l) a.offset.toNat (32*(shape a).records) := by
  simp only [records,origin,header,atOffset,itemsArea,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  rfl

theorem Decoded.inside (h : Decoded m l a) (v : l.Valid d) :
    Within (records l a) (itemsArea l) := by
  rw [records_eq]
  exact offset_within (table_in v).1 (Nat.le_trans h.fits h.capacity)
    (Nat.mul_pos (by decide) (records_pos a))

theorem Decoded.records_in (h : Decoded m l a) (v : l.Valid d) :
    Within (records l a) l.scratch := (h.inside v).trans (table_in v)

theorem Decoded.origin_nat (h : Decoded m l a) (v : l.Valid d) :
    (origin l a).toNat = l.scratch.base.toNat + 23776 + a.offset.toNat := by
  have bound := scratch_size v
  have low := h.low
  have cap := h.capacity
  have fits := h.fits
  have pos := records_pos a
  simp only [origin,header,BitVec.toNat_add,show (23776 : Word).toNat = 23776 from rfl]
  omega

theorem descriptor_in (j : Nat) (fit : j < (shape a).records) (valid : (records l a).Valid) :
    Within ⟨location l a j,32⟩ (records l a) :=
  offset_within (off := 32*j) valid (by change 32*j+32 ≤ 32*(shape a).records; omega) (by decide)

theorem Decoded.location_nat (h : Decoded m l a) (v : l.Valid d) (fit : j < (shape a).records) :
    (location l a j).toNat = (origin l a).toNat + 32*j :=
  offset_nat (off := 32*j) (n := 32) (h.records_in v).1
    (by change 32*j+32 ≤ 32*(shape a).records; omega) (by decide)

theorem Decoded.nonzero (h : Decoded m l a) (v : l.Valid d) (fit : j < (shape a).records) :
    location l a j ≠ 0#64 := by
  have base := h.origin_nat v
  have here := h.location_nat v fit
  intro no
  rw [no] at here
  change 0 = _ at here
  omega

theorem Decoded.field_nonzero (h : Decoded m l a) (v : l.Valid d)
    (hit : a.children[r.toNat]? = some x) : field l a r ≠ 0 := by
  rw [field_hit l hit]
  exact h.nonzero v (j := first a r) (first_bounds hit)

theorem Decoded.field_in (h : Decoded m l a) (v : l.Valid d) (present : field l a r ≠ 0#64) :
    Within ⟨field l a r,32⟩ l.scratch := by
  cases hit : a.children[r.toNat]? with
  | none => exact False.elim (present (field_missing l hit))
  | some x =>
    rw [field_hit l hit]
    exact (descriptor_in _ (first_bounds hit) (h.records_in v).1).trans (h.records_in v)

end Discv5.OnPong
