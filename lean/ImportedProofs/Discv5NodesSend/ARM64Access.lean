import ImportedProofs.Discv5NodesSend.Permissions
import ImportedProofs.Discv5NodesSend.ARM64Pub

namespace Discv5.NodesSend.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : State}

open SendMessage (Every Covers)

def localByte (l : Layout) (q : Address) :=
  (outer l).Contains q ∨ nested l q ∨ l.scratch.Contains q ∨ l.stateArea.Contains q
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

theorem authorize (o : Start l i r code initial) (k : Site) {e : Access}
    (pc : e.pc = sitePC initial.pc k)
    (reads : Operand l e.read) (writes : Operand l e.write) : Authorized l (callerCode initial).Contains e := by
  refine ⟨?_,reads,writes⟩
  intro n fit
  rw [pc,sitePC,BitVec.add_assoc,← BitVec.ofNat_add]
  apply Discv5.Bucket.ARM64.offset_in o.entry.callerCodeValid
  change 4*k.val+n < 176
  have := k.isLt
  omega

theorem frame_access (o : Start l i r code initial) (off w : Nat) (fit : off+w ≤ 96) :
    Operand l (some ((stack initial).base + BitVec.ofNat 64 off,w)) := by
  intro j hj
  apply Or.inl
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have ok := o.space.outer_valid
  rw [o.parent] at ok ⊢
  exact Crypto.ARM64.Imported.caller_region_contains_offset _ ok _ (by change off+j < 96; omega)

theorem frame_zero (o : Start l i r code initial) : Operand l (some ((stack initial).base,16)) := by
  have h := frame_access o 0 16 (by decide)
  change Operand l (some ((stack initial).base + 0#64,16)) at h
  rw [BitVec.add_zero] at h
  exact h

theorem cell_access (o : Start l i r code initial) {j : Nat} (fit : j < r.records.length) :
    Operand l (some (cell l.scratch.base (index r j),8)) := by
  intro k hk
  right; right; left
  change l.scratch.Contains (selectorAt l (r.start+j) + BitVec.ofNat 64 k)
  rw [selector_eq,BitVec.add_assoc,← BitVec.ofNat_add]
  have v := o.space.inner.valid
  have cap := o.source.range
  unfold Request.stop at cap
  exact Crypto.ARM64.Imported.caller_region_contains_offset _ v.scratch.1 _ (by have := v.room; omega)

theorem owned {q : Address} (hit : localByte l q) : privateByte l q :=
  hit.elim Or.inl fun h => h.elim private_stack fun v =>
    v.elim private_scratch fun w => .inr (.inr (.inr (.inl w)))

end Discv5.NodesSend.ARM64
