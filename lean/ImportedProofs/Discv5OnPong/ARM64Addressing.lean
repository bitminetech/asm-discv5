import ImportedProofs.Discv5OnPong.ARM64Ranges
namespace Discv5.OnPong.ARM64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {n j : Nat} {q : Address}

variable {c : Driver l i d code initial}

open SendMessage (Every Covers Within offset_within)

theorem mem_byte {r : Crypto.Baseline.Region} (valid : r.Valid) {j : Nat} (lt : j < r.bytes) :
    r.Contains (r.base+BitVec.ofNat 64 j) :=
  Crypto.ARM64.Imported.caller_region_contains_offset _ valid _ lt


def localByte (l : Layout) (q : Address) :=
  (own l).Contains q ∨ (outer l).Contains q ∨ Reply.Data l q
def Operand (l : Layout) : Option (Address × Nat) → Prop
  | none => True
  | some (q,n) => ∀ j < n, localByte l (q + BitVec.ofNat 64 j)

theorem Operand.inside {op} (h : Operand l op) : Covers (localByte l) op := by
  intro q n eq
  rw [eq] at h
  exact h

structure Authorized (l : Layout) (code : Address → Prop) (e : Access) : Prop where
  fetch : ∀ n < 4, code (e.pc + BitVec.ofNat 64 n)
  read : Operand l e.read
  write : Operand l e.write

theorem authorize (o : Start l i d code initial) (k : Site) {e : Access}
    (pc : e.pc = sitePC initial.pc k)
    (reads : Operand l e.read) (writes : Operand l e.write) : Authorized l (callerCode initial).Contains e := by
  refine ⟨?_,reads,writes⟩
  intro n fit
  rw [pc,sitePC,BitVec.add_assoc,← BitVec.ofNat_add]
  apply Discv5.Bucket.ARM64.offset_in o.entry.callerCodeValid
  change 4*k.val+n < 396
  have := k.isLt
  omega

theorem frame_access (o : Start l i d code initial) (off w : Nat) (fit : off+w ≤ 96) :
    Operand l (some ((stack initial).base + BitVec.ofNat 64 off,w)) := by
  intro j hj
  apply Or.inl
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have ok := o.envelope.valid
  rw [o.parent] at ok ⊢
  exact Crypto.ARM64.Imported.caller_region_contains_offset _ ok _ (by change off+j < 96; omega)

theorem frame_zero (o : Start l i d code initial) : Operand l (some ((stack initial).base,16)) := by
  have h := frame_access o 0 16 (by decide)
  change Operand l (some ((stack initial).base + 0#64,16)) at h
  rw [BitVec.add_zero] at h
  exact h

theorem scratch_access {size : Nat}
    (area : Within ⟨q,size⟩ l.scratch) : Operand l (some (q,size)) :=
  fun _ fit => .inr (.inr (.inr (.inl (area.2 _ (mem_byte area.1 fit)))))

theorem size_access (o : Start l i d code initial) :
    Operand l (some (l.scratch.base+72#64,8)) :=
  scratch_access (offset_within (off := 72) o.before.valid.scratch.1
    (by have := o.before.valid.room; omega) (by decide))

theorem descriptor_access (o : Start l i d code initial) (present : ipRoot l i.query ≠ 0#64)
    (off : Nat) (ok : off+8 ≤ 32) :
    Operand l (some (ipRoot l i.query+BitVec.ofNat 64 off,8)) := by
  have sub := o.before.decoded.field_in (r := 2) o.before.valid present
  exact scratch_access ((offset_within (off := off) (n := 8) sub.1 ok (by decide)).trans sub)

theorem kind_access (o : Start l i d code initial) (present : ipRoot l i.query ≠ 0#64) :
    Operand l (some (ipRoot l i.query,8)) := by
  have use := descriptor_access o present 0 (by decide)
  change Operand l (some (ipRoot l i.query+0#64,8)) at use
  rwa [BitVec.add_zero] at use

theorem output_access (o : Start l i d code initial) (room : 80 ≤ d.capacity - 24 - d.used)
    (off : Nat) (ok : off+8 ≤ 80) :
    Operand l (some (baseAt l d off,8)) := by
  have area := piece_in o.before.valid room ok (by decide)
  exact fun _ fit => .inr (.inr (.inr (.inr (area.2 _ (mem_byte area.1 fit)))))

theorem peer_access (o : Start l i d code initial) (fit : peerOf i < NodeFind.slotCount) :
    Operand l (some (member l (peerOf i)+112#64,8)) := by
  have sub := member_in o.before.valid fit
  have area := (offset_within (off := 112) (n := 8) sub.1 (by exact of_decide_eq_true rfl) (by decide)).trans sub
  exact fun _ lt => .inr (.inr (.inl (area.2 _ (mem_byte area.1 lt))))

end Discv5.OnPong.ARM64
