import ImportedProofs.Discv5OnPing.Permissions
import ImportedProofs.Discv5OnPing.ARM64Bound

namespace Discv5.OnPing.ARM64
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
  change 4*k.val+n < 160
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

theorem work_access (o : Start l i r code initial) (off : Nat) (fit : off+8 ≤ 64) :
    Operand l (some (l.scratch.base+BitVec.ofNat 64 off,8)) := by
  intro j hj
  right; right; left
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have v := o.space.inner.valid
  exact Crypto.ARM64.Imported.caller_region_contains_offset _ v.scratch.1 _ (by have := v.room; omega)

theorem state_access (o : Start l i r code initial) :
    Operand l (some (l.state+104#64,8)) := by
  intro j hj
  right; right; right
  change l.stateArea.Contains (l.stateArea.base + BitVec.ofNat 64 104 + BitVec.ofNat 64 j)
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact Crypto.ARM64.Imported.caller_region_contains_offset _ o.space.inner.valid.state.1 _
    (by change 104+j < 245392; omega)

theorem sender_access (o : Start l i r code initial) (off : Nat) (fit : off ≤ 8) :
    Operand l (some (sender l+BitVec.ofNat 64 off,8)) := by
  change Operand l (some (l.scratch.base+BitVec.ofNat 64 32+BitVec.ofNat 64 off,8))
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact work_access o _ (by omega)

theorem owned {q : Address} (hit : localByte l q) : privateByte l q :=
  hit.elim Or.inl fun h => h.elim private_stack fun v =>
    v.elim private_scratch fun w => .inr (.inr (.inr (.inl w)))

end Discv5.OnPing.ARM64
