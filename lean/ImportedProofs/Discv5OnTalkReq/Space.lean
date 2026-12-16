import ImportedProofs.Discv5OnTalkReq.Ref

namespace Discv5.OnTalkReq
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

def destination (l : Layout) (id : Id) :=
  ReqidOut.endPointer (Reply.payload l).base id

structure Space (l : Layout) (i : Input) (id : Id) (code : Address → Prop) : Prop where
  idSize : id.length ≤ 8
  inner : Reply.Space l i (response id) (loan l code)
  top : l.sp.toNat + (upper l).bytes + l.linkBytes + (outer l).bytes ≤ 2^64
  separate : ∀ q, code q → ¬ (outer l).Contains q

variable {l : Layout} {i : Input} {id : Id} {code : Address → Prop} {q : Address}

namespace Space
variable (g : Space l i id code)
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

theorem field_byte (j : Nat) (h : j < (response id).payload.length) :
    (Reply.fields l (response id)).Contains ((Reply.payload l).base + BitVec.ofNat 64 j) :=
  Crypto.ARM64.Imported.caller_region_contains_offset _ g.inner.source.1 j h

theorem last : (Reply.fields l (response id)).Contains (destination l id) :=
  g.field_byte _ (by rw [length]; omega)

theorem text (h : loan l code q) :
    footprint l code q ∧ ¬ nested l q ∧ ¬ (Reply.fields l (response id)).Contains q := by
  obtain ⟨a,b⟩ := g.inner.text q h
  exact ⟨.inl h,fun t => t.elim a (fun p => b (.inl p)),
    fun x => b (.inr (.inr (.inl (g.inner.source.2 _ x))))⟩

theorem data (h : Reply.Data l q) :
    footprint l code q ∧ ¬ (outer l).Contains q ∧ ¬ nested l q := by
  obtain ⟨f,a,b⟩ := g.inner.data h
  exact ⟨f,fun o => (g.inner.text _ (.inr o)).2 (.inr h),fun t => t.elim a b⟩

theorem start : (Reply.payload l).base.toNat = l.scratch.base.toNat + 11016 :=
  offset_nat g.inner.valid.scratch.1 (n := 1280) (by have := g.inner.valid.room; omega) (by decide)

theorem distinct (j : Nat) (h : j < (ReqidOut.reference id).length) :
    (Reply.payload l).base + BitVec.ofNat 64 j ≠ destination l id := by
  have len := g.inner.limit.2
  rw [length] at len
  unfold destination ReqidOut.endPointer
  intro eq
  have diff := congrArg (fun x => x - (Reply.payload l).base) eq
  simp only [BitVec.add_comm (Reply.payload l).base,BitVec.add_sub_cancel] at diff
  have nat := congrArg BitVec.toNat diff
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at nat
  omega

end Space
end Discv5.OnTalkReq
