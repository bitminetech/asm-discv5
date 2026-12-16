import ImportedProofs.Discv5OnTalkReq.ARM64Pub

namespace Discv5.OnTalkReq.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {id : Id} {code : Address → Prop}
variable {initial s t : State}

open SendMessage (Every Covers)

def localByte (l : Layout) (id : Id) (q : Address) :=
  (outer l).Contains q ∨ nested l q ∨ q = (OnTalkReq.destination l id)
def Operand (l : Layout) (id : Id) : Option (Address × Nat) → Prop
  | none => True
  | some (q,n) => ∀ j < n, localByte l id (q + BitVec.ofNat 64 j)

theorem Operand.inside {op} (h : Operand l id op) : Covers (localByte l id) op := by
  intro q n eq
  rw [eq] at h
  exact h

structure Authorized (l : Layout) (id : Id) (code : Address → Prop) (e : Access) : Prop where
  fetch : ∀ n < 4, code (e.pc + BitVec.ofNat 64 n)
  read : Operand l id e.read
  write : Operand l id e.write

theorem authorize (o : Start l i id code initial) (k : Site) {e : Access}
    (pc : e.pc = sitePC initial.pc k)
    (reads : Operand l id e.read) (writes : Operand l id e.write) : Authorized l id (callerCode initial).Contains e := by
  refine ⟨?_,reads,writes⟩
  intro n fit
  rw [pc,sitePC,BitVec.add_assoc,← BitVec.ofNat_add]
  apply Discv5.Bucket.ARM64.offset_in o.entry.callerCodeValid
  change 4*k.val+n < 88
  have := k.isLt
  omega

theorem frame_access (o : Start l i id code initial) (off w : Nat) (fit : off+w ≤ 96) :
    Operand l id (some ((stack initial).base + BitVec.ofNat 64 off,w)) := by
  intro j hj
  apply Or.inl
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have ok := o.space.outer_valid
  rw [o.parent] at ok ⊢
  exact Crypto.ARM64.Imported.caller_region_contains_offset _ ok _ (by change off+j < 96; omega)

theorem frame_zero (o : Start l i id code initial) : Operand l id (some ((stack initial).base,16)) := by
  have h := frame_access o 0 16 (by decide)
  change Operand l id (some ((stack initial).base + 0#64,16)) at h
  rw [BitVec.add_zero] at h
  exact h

theorem byte_access (l : Layout) (id : Id) : Operand l id (some ((OnTalkReq.destination l id),1)) := by
  intro j hj
  right
  right
  have eq : j = 0 := by omega
  subst j
  exact BitVec.add_zero _

end Discv5.OnTalkReq.ARM64
