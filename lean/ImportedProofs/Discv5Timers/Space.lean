import ImportedProofs.Discv5Timers.Choice
import ImportedProofs.Discv5RequestEnd.Effects
import ImportedProofs.Discv5LookupStart.Result
import ImportedProofs.Discv5RequestStart.Result

namespace Discv5.Timers
open RequestDispatch
open SendMessage (Layout Within offset_within offsets_apart offset_nat)
open SendMessage.Layout (atOffset)
open Crypto.Baseline (Address Region)
open Arm64 (Memory)

set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

/-- The deepest calls are retirement and refresh. The other two
    call sites use less of the same private stack. -/
def top (l : Layout) : Word :=
  (LookupStart.own l).base + BitVec.ofNat 64 (LookupStart.own l).bytes

def own (l : Layout) : Region := ⟨top l,(LookupStart.own l).bytes⟩

def borrow (l : Layout) (code : Word → Prop) (q : Word) := code q ∨ (own l).Contains q
def reserve (l : Layout) (code : Word → Prop) := LookupStart.reserve l (borrow l code)
def footprint (l : Layout) (code : Word → Prop) := Reply.footprint l (reserve l code)

def advanceLayout (l : Layout) : Layout :=
  {l with sp := l.sp + BitVec.ofNat 64 (LookupStart.own l).bytes}

def pingLayout (l : Layout) : Layout :=
  {l with sp := LookupStart.top l - BitVec.ofNat 64 l.linkBytes}

def depth (l : Layout) :=
  l.stack.bytes + (Reply.upper l).bytes + (LookupAdvance.outer l).bytes +
    (LookupStart.own l).bytes + (own l).bytes

structure Bounds (l : Layout) (code : Word → Prop) : Prop where
  child : LookupStart.Bounds l (borrow l code)
  apart : ∀ q, borrow l code q → ¬ Reply.Data l q
  room : (LookupStart.own l).base.toNat + (LookupStart.own l).bytes + (own l).bytes ≤ 2^64
  separate : ∀ q, code q → ¬ (own l).Contains q

variable {l : Layout} {code : Word → Prop} {d : SendMessage.Input} {q : Word}

theorem depth_eq (l : Layout) :
    depth l = match l.isa with | .arm64 => 4464 | .x86_64 => 4328 | .riscv64 => 4624 := by
  cases e : l.isa <;> simp [depth,own,LookupStart.own,LookupAdvance.outer,Reply.upper,
    Layout.stack,Layout.depth,Layout.own,Layout.linkBytes,Layout.frame,
    PacketEncode.Frame.linkSize,PacketEncode.Frame.depth,e]

theorem ping_upper (l : Layout) : Reply.upper (pingLayout l) = LookupStart.own l := by
  unfold Reply.upper LookupStart.own
  change (⟨LookupStart.top l - BitVec.ofNat 64 l.linkBytes + BitVec.ofNat 64 l.linkBytes,_⟩ : Region) = _
  rw [BitVec.sub_add_cancel]
  cases e : l.isa <;> simp [pingLayout,e]

theorem advance_top (l : Layout) :
    (LookupAdvance.outer (advanceLayout l)).base +
      BitVec.ofNat 64 (LookupAdvance.outer (advanceLayout l)).bytes = top l := by
  change l.sp + BitVec.ofNat 64 (LookupStart.own l).bytes + BitVec.ofNat 64 (Reply.upper l).bytes +
    BitVec.ofNat 64 l.linkBytes + BitVec.ofNat 64 (LookupAdvance.outer l).bytes =
    l.sp + BitVec.ofNat 64 (Reply.upper l).bytes + BitVec.ofNat 64 l.linkBytes +
      BitVec.ofNat 64 (LookupAdvance.outer l).bytes + BitVec.ofNat 64 (LookupStart.own l).bytes
  ac_rfl

theorem Bounds.top_nat (g : Bounds l code) :
    (top l).toNat = (LookupStart.own l).base.toNat + (LookupStart.own l).bytes := by
  have h := g.room
  have pos : 0 < (own l).bytes := by unfold own LookupStart.own; cases l.isa <;> simp
  rw [top,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

theorem Bounds.valid (g : Bounds l code) : (own l).Valid := by
  change (top l).toNat + (own l).bytes ≤ 2^64
  rw [g.top_nat]
  exact g.room

theorem Bounds.aligned (g : Bounds l code) (v : l.Valid d) : (top l).toNat % 16 = 0 := by
  rw [g.top_nat]
  change ((LookupStart.top l).toNat + (LookupStart.own l).bytes) % 16 = 0
  rw [g.child.top_nat]
  have h := v.stackAlign
  simp only [LookupStart.own,LookupAdvance.outer,Reply.upper,Layout.linkBytes,PacketEncode.Frame.linkSize] at h ⊢
  cases e : l.isa <;> simp [e] at h ⊢ <;> omega

theorem Bounds.data (g : Bounds l code) (hit : Reply.Data l q) :
    footprint l code q ∧ ¬ (own l).Contains q :=
  ⟨.inr (.inr (.inr hit)),fun bad => g.apart q (.inr bad) hit⟩

theorem Bounds.text (g : Bounds l code) (hit : code q) :
    footprint l code q ∧ ¬ (own l).Contains q ∧ ¬ Reply.Data l q :=
  ⟨.inl (.inl (.inl (.inl hit))),g.separate q hit,g.apart q (.inl hit)⟩

end Discv5.Timers
