import ImportedProofs.Discv5Reply.Data

namespace Discv5.Reply
open SendMessage MsgFinish
open Crypto.Baseline (Region Address)
open Layout (atOffset)

/-- The two children use the same entry SP. The x86-64 return slot
    immediately below the saved frame is private to the active child. -/
def upper (l : Layout) : Region :=
  ⟨l.sp + BitVec.ofNat 64 l.linkBytes,
   match l.isa with | .arm64 => 96 | .x86_64 => 64 | .riscv64 => 112⟩

def loan (l : Layout) (code : Address → Prop) (q : Address) :=
  code q ∨ (upper l).Contains q

def footprint (l : Layout) (code : Address → Prop) (q : Address) :=
  code q ∨ (upper l).Contains q ∨ privateArea l q

structure Space (l : Layout) (i : Input) (r : Request) (code : Address → Prop) : Prop where
  content : Assembled r i
  reply : l.origin = .reply
  offset : l.messageOffset = 24
  valid : l.Valid i
  top : l.sp.toNat + l.linkBytes + (upper l).bytes ≤ 2^64
  frame : ∀ q, (upper l).Contains q →
    ¬ l.stateArea.Contains q ∧ ¬ l.scratch.Contains q ∧ ¬ l.actions.Contains q
  text : ∀ q, code q → ¬ (upper l).Contains q ∧ ¬ privateArea l q

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}

theorem upper_pos (l : Layout) : 0 < (upper l).bytes := by
  unfold upper
  cases l.isa <;> exact Nat.succ_pos _

def extent (r : Request) :=
  fixedSize + 1 + (header (BitVec.ofNat 64 r.payload.length)).length + r.payload.length

def message (l : Layout) (r : Request) : Region := ⟨l.plaintext.base,extent r⟩
def fields (l : Layout) (r : Request) : Region := ⟨(payload l).base,r.payload.length⟩

namespace Space
variable (g : Space l i r code)
include g

theorem upper_base : (upper l).base.toNat = l.sp.toNat + l.linkBytes := by
  have hi := g.top
  have pos := upper_pos l
  change (l.sp + BitVec.ofNat 64 l.linkBytes).toNat = _
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]

theorem upper_valid : (upper l).Valid := by
  have h := g.top
  rw [← g.upper_base] at h
  exact h

theorem apart : (upper l).Disjoint l.stack := by
  have lo : l.stack.base.toNat = l.sp.toNat - l.depth :=
    Layout.stack_start g.valid (Nat.le_refl _)
  have n : l.stack.bytes = l.depth + l.linkBytes := rfl
  have up := g.upper_base
  have fit := g.valid.stackRoom
  intro q h
  unfold Region.Contains at h
  omega

theorem separate : CodeSeparate l (loan l code) := by
  intro q hit
  rcases hit with text|saved
  · exact (g.text q text).2
  obtain ⟨a,b,c⟩ := g.frame q saved
  rintro (st|state|scratch|actions)
  · exact g.apart q ⟨saved,st⟩
  · exact a state
  · exact b scratch
  · exact c actions

theorem limit : extent r ≤ 1304 ∧ r.payload.length ≤ 1280 := by
  have fit := g.content.room.2
  unfold capacity at fit
  unfold extent fixedSize
  omega

theorem count : (BitVec.ofNat 64 r.payload.length).toNat = r.payload.length :=
  (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt g.content.room.1)

theorem destination : Within l.plaintext l.scratch :=
  offset_within g.valid.scratch.1 (by have := g.valid.room; omega) (by decide)

theorem prefixBytes : Within (message l r) l.plaintext := by
  have fit := g.limit.1
  have ok := g.destination.1
  have size : l.plaintext.bytes = 1304 := rfl
  unfold Region.Valid at ok
  unfold message
  constructor
  · change l.plaintext.base.toNat + extent r ≤ 2^64
    omega
  · intro q h
    change l.plaintext.base.toNat ≤ q.toNat ∧ q.toNat < l.plaintext.base.toNat + extent r at h
    unfold Region.Contains
    omega

theorem source : Within (fields l r) l.scratch := by
  have room := g.valid.room
  have fit := g.limit.2
  have ok := g.valid.scratch.1
  have base : (payload l).base.toNat = l.scratch.base.toNat + 11016 :=
    offset_nat ok (n := 1280) (by omega) (by decide)
  unfold Region.Valid at ok
  change Within ⟨(payload l).base,r.payload.length⟩ l.scratch
  constructor
  · change (payload l).base.toNat + r.payload.length ≤ 2^64
    omega
  · intro q h
    change (payload l).base.toNat ≤ q.toNat ∧ q.toNat < (payload l).base.toNat + r.payload.length at h
    unfold Region.Contains
    omega

theorem input_end : l.scratch.base.toNat + payloadOffset + r.payload.length < 2^64 := by
  have room := g.valid.room
  have fit := g.limit.2
  have ok := g.valid.scratch.1
  unfold Region.Valid at ok
  unfold payloadOffset
  omega

theorem independent : (fields l r).Disjoint (message l r) := by
  have room := g.valid.room
  have base : (payload l).base.toNat = l.scratch.base.toNat + 11016 :=
    offset_nat g.valid.scratch.1 (n := 1280) (by omega) (by decide)
  have dst : l.plaintext.base.toNat = l.scratch.base.toNat + 5472 :=
    offset_nat g.valid.scratch.1 (n := 1304) (by omega) (by decide)
  have fit := g.limit.1
  intro q hit
  simp only [Region.Contains,fields,message] at hit
  omega

theorem below {n : Nat} (h : n ≤ l.depth) : Within (⟨l.sp - BitVec.ofNat 64 n,n⟩ : Region) l.stack := by
  have a := Layout.stack_start g.valid h
  have b : l.stack.base.toNat = l.sp.toNat - l.depth :=
    Layout.stack_start g.valid (Nat.le_refl _)
  have size : l.stack.bytes = l.depth + l.linkBytes := rfl
  have room := g.valid.stackRoom
  have max := l.sp.isLt
  constructor
  · simp only [Region.Valid]; omega
  · intro q inside
    simp only [Region.Contains] at *
    omega

end Space
end Discv5.Reply
