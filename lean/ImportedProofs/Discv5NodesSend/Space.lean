import ImportedProofs.Discv5NodesSend.Ref

namespace Discv5.NodesSend
open SendMessage
open Crypto.Baseline (Region Address)
open Reply (upper)
set_option maxRecDepth 9000

def level (l : Layout) := l.sp + BitVec.ofNat 64 (upper l).bytes

def outer (l : Layout) : Region :=
  ⟨level l + BitVec.ofNat 64 l.linkBytes, (upper l).bytes⟩

def loan (l : Layout) (code : Address → Prop) (q : Address) :=
  code q ∨ (outer l).Contains q

def footprint (l : Layout) (code : Address → Prop) :=
  Reply.footprint l (loan l code)

def SaveFrame (l : Layout) (code : Address → Prop) (m n : Arm64.Memory) :=
  ∀ q, footprint l code q → ¬ (outer l).Contains q → n.read8 q = m.read8 q

def nested (l : Layout) (q : Address) := (upper l).Contains q ∨ l.stack.Contains q

def destination (l : Layout) (r : Request) :=
  ReqidOut.endPointer (Reply.payload l).base r.id

structure Space (l : Layout) (i : Input) (r : Request) (code : Address → Prop) : Prop where
  valid : Valid r
  recipient : i.destination = r.source
  inner : Reply.Space l i (response r) (loan l code)
  top : l.sp.toNat + (upper l).bytes + l.linkBytes + (outer l).bytes ≤ 2^64
  separate : ∀ q, code q → ¬ (outer l).Contains q

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop} {q : Address}

namespace Space
variable (g : Space l i r code)
include g

theorem level_nat : (level l).toNat = l.sp.toNat + (upper l).bytes := by
  have hi := g.top
  have pos : 0 < (outer l).bytes := Reply.upper_pos l
  rw [level,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]

theorem outer_valid : (outer l).Valid := by
  have hi := g.top
  have pos : 0 < (outer l).bytes := Reply.upper_pos l
  change (level l + BitVec.ofNat 64 l.linkBytes).toNat + (outer l).bytes ≤ 2^64
  rw [BitVec.toNat_add,g.level_nat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  exact hi

theorem field_byte (j : Nat) (h : j < (response r).payload.length) :
    (Reply.fields l (response r)).Contains ((Reply.payload l).base + BitVec.ofNat 64 j) :=
  Crypto.ARM64.Imported.caller_region_contains_offset _ g.inner.source.1 j h

theorem text (h : loan l code q) :
    footprint l code q ∧ ¬ nested l q ∧ ¬ (Reply.fields l (response r)).Contains q := by
  obtain ⟨a,b⟩ := g.inner.text q h
  exact ⟨.inl h,fun t => t.elim a (fun p => b (.inl p)),
    fun x => b (.inr (.inr (.inl (g.inner.source.2 _ x))))⟩

theorem data (h : Reply.Data l q) :
    footprint l code q ∧ ¬ (outer l).Contains q ∧ ¬ nested l q := by
  obtain ⟨f,a,b⟩ := g.inner.data h
  exact ⟨f,fun o => (g.inner.text _ (.inr o)).2 (.inr h),fun t => t.elim a b⟩

theorem start : (Reply.payload l).base.toNat = l.scratch.base.toNat + 11016 :=
  offset_nat g.inner.valid.scratch.1 (n := 1280) (by have := g.inner.valid.room; omega) (by decide)

end Space

def atField (l : Layout) (n : Nat) : Address :=
  (Reply.payload l).base + BitVec.ofNat 64 n

def chunk (l : Layout) (prefixBytes bytes : Id) : Region :=
  ⟨atField l prefixBytes.length,bytes.length⟩

theorem payload_size (r : Request) :
    (response r).payload.length = r.idBytes.length + r.totalBytes.length + r.header.length +
      r.body.length := by simp only [response,Request.first,List.length_append]

theorem Space.chunk_inside (g : Space l i r code) {a b : Id}
    (bound : a.length + b.length ≤ (response r).payload.length) :
    Within (chunk l a b) (Reply.fields l (response r)) := by
  by_cases h : b.length = 0
  · have size : (chunk l a b).bytes = 0 := h
    constructor
    · unfold Crypto.Baseline.Region.Valid
      rw [size,Nat.add_zero]
      exact Nat.le_of_lt (BitVec.isLt _)
    · intro x hx
      have upper := hx.2
      rw [size] at upper
      exact False.elim (by have := hx.1; omega)
  exact offset_within g.inner.source.1 bound (by omega)

end Discv5.NodesSend
