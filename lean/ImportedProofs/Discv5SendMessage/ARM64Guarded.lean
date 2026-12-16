import ImportedProofs.Discv5SendMessage.Operands
import ImportedProofs.Discv5SendMessage.ARM64Labels

namespace Discv5.SendMessage.ARM64
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : State} {j : Nat} {code : Address → Prop}


open Discv5.Bucket.ARM64 (pushed stack Access)
variable {initial : State} {c : Context l i code}

structure Authorized (l : Layout) (code : Address → Prop) (e : Access) : Prop where
  fetch : ∀ n < 4, code (e.pc + BitVec.ofNat 64 n)
  read : Operand l e.read
  write : Operand l e.write

def Inspected (l : Layout) (code : Address → Prop) : Label → Prop
  | .body xs => Every (Authorized l code) xs
  | _ => True

theorem authorize (o : Origin c initial) (k : Site) {e : Access}
    (pc : e.pc = sitePC initial.pc k)
    (reads : Operand l e.read) (writes : Operand l e.write) : Authorized l (callerCode initial).Contains e := by
  refine ⟨?_,reads,writes⟩
  intro n fit
  rw [pc,sitePC,BitVec.add_assoc,← BitVec.ofNat_add]
  apply Discv5.Bucket.ARM64.offset_in o.entry.callerCodeValid
  change 4*k.val+n < 372
  have := k.isLt
  omega

theorem stack_access (o : Origin c initial) (n off w : Nat)
    (fit : n ≤ 96) (endAt : off + w ≤ n) (pos : 0 < w) :
    Operand l (some (initial.sp - BitVec.ofNat 64 n + BitVec.ofNat 64 off,w)) := by
  rw [← o.sp]
  refine stack_operand o.v n off w ?_ ?_ pos
  · rw [Layout.depth_exact,o.a]
    exact fit.trans (by decide)
  · exact endAt.trans (Nat.le_add_right _ _)

end Discv5.SendMessage.ARM64
