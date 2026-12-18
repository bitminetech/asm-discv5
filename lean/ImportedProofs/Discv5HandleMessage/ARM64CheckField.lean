import ImportedProofs.Discv5HandleMessage.ARM64DecideRoot

namespace Discv5.HandleMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 475000

open SendMessage (Layout Word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : State}

variable {q kind w : Address}

def kindState (base q kind : Address) (s : State) :=
  checkKindState base kind (missingIdState base q s)

def kindTrace (base q : Address) :=
  missingIdTrace base ++ checkKindTrace base q

theorem present_field (entry : SaveEntry initial) (cur : Cursor initial 45 s)
    (result : s.readReg64 (.gpr 0) = q) (present : q ≠ 0#64)
    (value : s.mem.read64 q = kind) (read : s.mem.canRead q 8 = true) :
    Replay initial.pc (continuation initial) s (kindTrace initial.pc q) (kindState initial.pc q kind s) ∧
    Cursor initial (nestedIdTarget kind) (kindState initial.pc q kind s) := by
  obtain ⟨test,after⟩ := missingId_run entry cur result
  have valid : missingIdTarget q = 46 := by simp [missingIdTarget,missingIdJump,present]
  rw [valid] at after
  obtain ⟨check,whereTo⟩ := checkKind_run (q := q) (kind := kind) entry after result value read
  exact ⟨test.append check,whereTo⟩

theorem kind_facts (base q kind : Address) (s : State) (result : s.readReg64 (.gpr 0) = q) :
    (kindState base q kind s).mem = s.mem ∧
      (kindState base q kind s).readReg64 (.gpr 23) = q := by
  exact ⟨rfl,result⟩

theorem size_facts (base w : Address) (t : State) :
    (checkSizeState base w t).mem = t.mem ∧
      (checkSizeState base w t).readReg64 (.gpr 23) = t.readReg64 (.gpr 23) ∧
      (checkSizeState base w t).readReg64 (.gpr 20) = w := by
  exact ⟨rfl,rfl,rfl⟩

theorem byte_field (entry : SaveEntry initial) (cur : Cursor initial 45 s)
    (result : s.readReg64 (.gpr 0) = q) (present : q ≠ 0#64)
    (byte : s.mem.read64 q = 1#64)
    (value : s.mem.read64 (q+16#64) = w)
    (read : s.mem.canRead q 8 = true)
    (size : s.mem.canRead (q+16#64) 8 = true) :
    ∃ u, Replay initial.pc (continuation initial) s (kindTrace initial.pc q ++ checkSizeTrace initial.pc q) u ∧
      Cursor initial (longIdTarget w) u ∧
      u.mem = s.mem ∧ u.readReg64 (.gpr 23) = q ∧ u.readReg64 (.gpr 20) = w ∧
      u = checkSizeState initial.pc w (kindState initial.pc q 1#64 s) := by
  obtain ⟨a,pc⟩ := present_field entry cur result present byte read
  let t := kindState initial.pc q 1#64 s
  obtain ⟨same,ptr⟩ := kind_facts initial.pc q 1#64 s result
  rw [show nestedIdTarget 1#64 = 50 from rfl] at pc
  rw [← same] at value size
  obtain ⟨b,done⟩ := checkSize_run entry pc ptr value size
  obtain ⟨saved,addr,len⟩ := size_facts initial.pc w t
  exact ⟨_,a.append b,done,saved.trans same,addr.trans ptr,len,rfl⟩

end Discv5.HandleMessage.ARM64
