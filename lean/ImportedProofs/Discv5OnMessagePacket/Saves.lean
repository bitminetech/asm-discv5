import ImportedProofs.Discv5OnMessagePacket.Borrow
import ImportedProofs.Discv5PacketEncode.Agreement

namespace Discv5.OnMessagePacket
open Crypto.Baseline (Address Region)
open SendMessage (Layout Within)
open PacketEncode (SameBytes)
open Arm64 (Memory)

def saveDepth (l : Layout) : Nat :=
  match l.isa with | .arm64 => 96 | .x86_64 => 56 | .riscv64 => 112

def resumeSP (l : Layout) := l.sp - BitVec.ofNat 64 (saveDepth l)
def callSP (l : Layout) := l.sp - BitVec.ofNat 64 (saveDepth l + l.linkBytes)

/-- Include the incoming return address on x86-64. The outgoing CALL
    pushes its own address strictly below this range. -/
def saves (l : Layout) : Region := ⟨resumeSP l,saveDepth l + l.linkBytes⟩

variable {l : Layout} {d : SendMessage.Input} {q : Address}

theorem save_depth (l : Layout) : saveDepth l + l.linkBytes ≤ l.depth := by
  cases h : l.isa <;>
    simp [saveDepth,Layout.linkBytes,Layout.depth,Layout.own,Layout.frame,
      PacketEncode.Frame.linkSize,PacketEncode.Frame.depth,h]

theorem lower_stack (v : l.Valid d) {n : Nat} (fit : n ≤ l.depth) :
    (l.sp - BitVec.ofNat 64 n).toNat = l.sp.toNat - n := by
  have low := v.stackRoom
  have high := l.sp.isLt
  have eq : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,eq]; omega),eq]

theorem saves_inside (v : l.Valid d) : Within (saves l) l.stack := by
  have fit := save_depth l
  have low := v.stackRoom
  have high := v.stackTop
  have sp : (saves l).base.toNat = l.sp.toNat - saveDepth l := lower_stack v (by omega)
  have bottom : l.stack.base.toNat = l.sp.toNat - l.depth := lower_stack v (Nat.le_refl _)
  have size : (saves l).bytes = saveDepth l + l.linkBytes := rfl
  have len : l.stack.bytes = l.depth + l.linkBytes := rfl
  unfold Within Region.Valid Region.Contains
  constructor
  · omega
  · intro addr h; omega

theorem saves_above (v : l.Valid d) (hit : (saves l).Contains q) :
    (callSP l).toNat ≤ q.toNat ∧ (resumeSP l).toNat ≤ q.toNat := by
  have low : (resumeSP l).toNat ≤ q.toNat := hit.1
  refine ⟨?_,low⟩
  unfold resumeSP at low
  have fit := save_depth l
  rw [lower_stack v (by omega)] at low
  rw [callSP,lower_stack v fit]
  omega

theorem saves_private (v : l.Valid d) (hit : (saves l).Contains q) :
    ¬PacketData l q := by
  have st := (saves_inside v).2 q hit
  rintro (ctx|action|state)
  · exact v.stackScratch q ⟨st,ctx⟩
  · exact v.stackActions q ⟨st,action⟩
  · exact v.stackState q ⟨st,state⟩

theorem saves_child (v : l.Valid d) {sp : Address} {depth : Nat}
    (hit : (saves l).Contains q) (below : depth ≤ sp.toNat)
    (ptr : sp = callSP l) : ¬(childArea sp depth).Contains q := by
  have high := sp.isLt
  have bound := (saves_above v hit).1
  rw [← ptr] at bound
  have sub : (childArea sp depth).base.toNat = sp.toNat - depth := by
    have eq : (BitVec.ofNat 64 depth).toNat = depth := by
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    change (sp - BitVec.ofNat 64 depth).toNat = _
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,eq]; exact below),eq]
  intro bad
  have upper : q.toNat < (childArea sp depth).base.toNat + depth := bad.2
  omega

theorem saves_call (v : l.Valid d) (hit : (saves l).Contains q) :
    ¬(Region.mk (callSP l) l.linkBytes).Contains q := by
  have low := (saves_above v hit).2
  have fit := save_depth l
  have room := v.stackRoom
  rw [resumeSP,lower_stack v (by omega)] at low
  intro clobber
  have upper : q.toNat < (callSP l).toNat + l.linkBytes := clobber.2
  rw [callSP,lower_stack v fit] at upper
  omega

end Discv5.OnMessagePacket
