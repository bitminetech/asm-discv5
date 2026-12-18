import ImportedProofs.Discv5HandleMessage.ARM64Visibility

namespace Discv5.HandleMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 560000

open SendMessage (Layout Word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : State}


open SendMessage (Every Covers)
open Discv5.Bucket.ARM64 (stack)

/-- The entire directly addressed stack extent, including both x86 return slots. -/
def localStack (initial : State) : Crypto.Baseline.Region := ⟨(stack initial).base,96⟩

def localByte (l : Layout) (initial : State) (q : Address) :=
  (localStack initial).Contains q ∨ l.scratch.Contains q

def Operand (l : Layout) (initial : State) : Option (Address × Nat) → Prop
  | none => True
  | some (q,n) => ∀ j < n, localByte l initial (q + BitVec.ofNat 64 j)

theorem Operand.inside {op} (h : Operand l initial op) :
    Covers (localByte l initial) op := by
  intro q n eq
  rw [eq] at h
  exact h

structure Authorized (l : Layout) (initial : State) (code : Address → Prop)
    (e : Access) : Prop where
  fetch : ∀ n < 4, code (e.pc + BitVec.ofNat 64 n)
  read : Operand l initial e.read
  write : Operand l initial e.write

theorem authorize (entry : SaveEntry initial) (k : Site) {e : Access}
    (pc : e.pc = sitePC initial.pc k)
    (reads : Operand l initial e.read) (writes : Operand l initial e.write) : Authorized l initial (callerCode initial).Contains e := by
  refine ⟨?_,reads,writes⟩
  intro n fit
  rw [pc,sitePC,BitVec.add_assoc,← BitVec.ofNat_add]
  apply Discv5.Bucket.ARM64.offset_in entry.callerCodeValid
  change 4*k.val+n < 356
  have := k.isLt
  omega

abbrev Allowed (l : Layout) (initial : State) :=
  Authorized l initial (callerCode initial).Contains

theorem frame_access (valid : (localStack initial).Valid) (off w : Nat)
    (fit : off+w ≤ (localStack initial).bytes) :
    Operand l initial (some ((localStack initial).base + BitVec.ofNat 64 off,w)) := by
  intro j hj
  apply Or.inl
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact Crypto.ARM64.Imported.caller_region_contains_offset _ valid _ (by omega)

theorem frame_zero (valid : (localStack initial).Valid) :
    Operand l initial (some ((stack initial).base,16)) := by
  have h := frame_access (l := l) valid 0 16 (by change _ ≤ 96; decide)
  rw [BitVec.add_zero] at h
  exact h

end Discv5.HandleMessage.ARM64
