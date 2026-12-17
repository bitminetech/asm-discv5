import ImportedProofs.Discv5LookupStart.Permissions
import ImportedProofs.Discv5LookupStart.ARM64Cost
namespace Discv5.LookupStart.ARM64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.ARM64
open SendMessage (Layout)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

open SendMessage (Every Covers)

def localByte (l : Layout) (q : Address) :=
  (own l).Contains q ∨ (LookupAdvance.outer l).Contains q ∨ l.scratch.Contains q ∨ l.stateArea.Contains q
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

theorem authorize (o : Start l i book d code initial) (k : Site) {e : Access}
    (pc : e.pc = sitePC initial.pc k)
    (reads : Operand l e.read) (writes : Operand l e.write) : Authorized l (callerCode initial).Contains e := by
  refine ⟨?_,reads,writes⟩
  intro n fit
  rw [pc,sitePC,BitVec.add_assoc,← BitVec.ofNat_add]
  apply Discv5.Bucket.ARM64.offset_in o.entry.callerCodeValid
  change 4*k.val+n < 232
  have := k.isLt
  omega

theorem frame_access (o : Start l i book d code initial) (off w : Nat) (fit : off+w ≤ 96) :
    Operand l (some ((stack initial).base + BitVec.ofNat 64 off,w)) := by
  intro j hj
  apply Or.inl
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have ok := o.envelope.valid
  rw [o.parent] at ok ⊢
  exact Crypto.ARM64.Imported.caller_region_contains_offset _ ok _ (by change off+j < 96; omega)

theorem frame_zero (o : Start l i book d code initial) : Operand l (some ((stack initial).base,16)) := by
  have h := frame_access o 0 16 (by decide)
  change Operand l (some ((stack initial).base + 0#64,16)) at h
  rw [BitVec.add_zero] at h
  exact h

theorem work_access (o : Start l i book d code initial) (off : Nat) (fit : off+8 ≤ 32) :
    Operand l (some (l.scratch.base+BitVec.ofNat 64 off,8)) := by
  intro k hk
  right; right; left
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have room := o.space.valid.room
  exact mem_byte o.space.valid.scratch.1 (by omega)

theorem lookup_access (o : Start l i book d code initial) (j : Fin 4) :
    Operand l (some ((lookupArea l j).base+32,8)) := by
  intro r hr
  right; right; right
  change l.stateArea.Contains ((lookupArea l j).base + BitVec.ofNat 64 32 + _)
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have sub := lookup_inside o.space.valid j
  exact sub.2 _ (mem_byte sub.1 (by change 32+r < 1848; omega))

theorem marker_access (o : Start l i book d code initial) (bound : n < NodeFind.slotCount) :
    Operand l (some ((memberArea l n).base+104,1)) := by
  intro r hr
  right; right; right
  change l.stateArea.Contains ((memberArea l n).base + BitVec.ofNat 64 104 + _)
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have sub := member_inside o.space.valid bound
  exact sub.2 _ (mem_byte sub.1 (by change 104+r < 105; omega))
end Discv5.LookupStart.ARM64
