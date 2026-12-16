import ImportedProofs.Discv5OnPing.Frame
import Reference.Discv5MsgField

namespace Discv5.OnPing

open SendMessage (Layout Input Word Within offset_within offset_nat)
open Crypto.Baseline (Address Region)
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (recordAddress ethlibAddress EncodedTail)
open PacketEncode (SameBytes)
open Arm64 (Memory)

structure Table where
  offset : Word
  children : List Item

namespace Table

def shape (d : Table) := Reference.MsgField.Layout.ofChildren d.children
def header (l : Layout) : Region := Layout.atOffset l.scratch 23776 24
def records (l : Layout) (d : Table) : Region :=
  ⟨(header l).base + d.offset,32 * d.shape.records⟩
def field (l : Layout) (d : Table) := ethlibAddress (records l d).base (.list d.children) 1
def counts (l : Layout) (d : Table) (m : Memory) (j : Nat) :=
  m.read64 (recordAddress (records l d).base j + 24#64)

structure Decoded (m : Memory) (l : Layout) (d : Table) : Prop where
  valid : d.shape.Valid
  offset : m.read64 ((header l).base+8#64) = d.offset
  low : 24 ≤ d.offset.toNat
  aligned : d.offset.toNat % 8 = 0
  fits : d.offset.toNat + 32*d.shape.records ≤ (m.read64 (header l).base).toNat
  capacity : (m.read64 (header l).base).toNat ≤ 24 + 32*1280
  count : m.read64 ((header l).base+16#64) = BitVec.ofNat 64 d.shape.records
  list : m.read64 (records l d).base = 2#64
  root : counts l d m 0 = BitVec.ofNat 64 d.shape.records
  widths : EncodedTail (counts l d m) 1 d.shape.childSpans

variable {l : Layout} {i : Input} {m n : Memory} {d : Table}

theorem scratch_size (v : l.Valid i) :
    l.scratch.base.toNat + 23776 + 24 + 32*1280 ≤ 2^64 := by
  have room := v.room
  have top := v.scratch.1
  unfold Region.Valid at top
  omega

theorem header_in (v : l.Valid i) : Within (header l) l.scratch :=
  offset_within v.scratch.1 (by have := v.room; omega) (by decide)

theorem Decoded.records_in (h : Decoded m l d) (v : l.Valid i) :
    Within (records l d) l.scratch := by
  have sum : (records l d).base = l.scratch.base + BitVec.ofNat 64 (23776+d.offset.toNat) := by
    change l.scratch.base + BitVec.ofNat 64 23776 + d.offset = _
    rw [BitVec.ofNat_add,BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.add_assoc]
  have pos : 0 < d.shape.records := by unfold Reference.MsgField.Layout.records; omega
  have eq : records l d = Layout.atOffset l.scratch (23776+d.offset.toNat) (32*d.shape.records) :=
    congrArg (fun a => (⟨a,32*d.shape.records⟩ : Region)) sum
  rw [eq]
  exact offset_within v.scratch.1 (by have := v.room; have := h.fits; have := h.capacity; omega)
    (by omega)

theorem widths_kept (a b : Nat → Word) (spans : List Nat) (j : Nat)
    (data : EncodedTail a j spans)
    (eq : ∀ k < j + spans.sum, b k = a k)
    (pos : ∀ x ∈ spans, 0 < x) :
    EncodedTail b j spans := by
  induction spans generalizing j with
  | nil => trivial
  | cons x xs ih =>
    rw [List.sum_cons] at eq
    have hx := pos x List.mem_cons_self
    exact ⟨(eq j (by omega)).trans data.1,ih _ data.2 (fun k hk => eq k (by omega))
      (fun z hz => pos z (List.mem_cons_of_mem _ hz))⟩

theorem Decoded.keep (h : Decoded m l d) (v : l.Valid i) (same : SameBytes m n l.scratch) :
    Decoded n l d := by
  have head := same.inside (header_in v)
  have table := same.inside (h.records_in v)
  have eq : n.read64 (header l).base = m.read64 (header l).base := head.first (by simp [header,Layout.atOffset])
  have size : (records l d).bytes = 32*d.shape.records := rfl
  have pos : 0 < d.shape.records := by unfold Reference.MsgField.Layout.records; omega
  have count (j : Nat) (hj : j < d.shape.records) : counts l d n j = counts l d m j := by
    unfold counts recordAddress Reference.MsgField.recordSize
    rw [BitVec.add_assoc,show 24#64 = BitVec.ofNat 64 24 from rfl,← BitVec.ofNat_add]
    exact table.word _ (by omega)
  exact ⟨h.valid,(head.word 8 (by simp [header,Layout.atOffset])).trans h.offset,h.low,h.aligned,
    by rw [eq]; exact h.fits,by rw [eq]; exact h.capacity,(head.word 16 (by simp [header,Layout.atOffset])).trans h.count,
    (table.first (by omega)).trans h.list,(count 0 pos).trans h.root,
    widths_kept _ _ _ _ h.widths count h.valid.2⟩

theorem Decoded.field_in (h : Decoded m l d) (v : l.Valid i) (present : d.field l ≠ 0#64) :
    Within ⟨d.field l,24⟩ l.scratch := by
  have index : ∃ j < d.shape.records, d.field l = recordAddress (records l d).base j := by
    have positive := h.valid.2
    unfold shape Reference.MsgField.Layout.ofChildren at positive
    unfold field at present ⊢
    unfold shape Reference.MsgField.Layout.ofChildren
    cases e : d.children with
    | nil => rw [e] at present; exact (present rfl).elim
    | cons first rest =>
      cases rest with
      | nil => rw [e] at present; exact (present rfl).elim
      | cons second tail =>
        rw [e] at positive
        have nz := positive (Reference.MsgField.subtreeRecords second) (by simp)
        refine ⟨1 + Reference.MsgField.subtreeRecords first,?_,rfl⟩
        simp only [Reference.MsgField.Layout.records,List.map_cons,List.sum_cons]
        omega
  obtain ⟨j,hj,eq⟩ := index
  rw [eq]
  have sub : Within (Layout.atOffset (records l d) (32*j) 24) (records l d) :=
    offset_within (h.records_in v).1 (by change 32*j+24 ≤ 32*d.shape.records; omega) (by decide)
  exact sub.trans (h.records_in v)

end Table
end Discv5.OnPing
