import Proofs.Discv5PacketEncodeARM64Input
import Proofs.Discv5CloserARM64

namespace Discv5.PacketEncode.ARM64
open Arm64
open Discv5.Model.Closer.ARM64 (compareFlags compare_zero compare_carry)

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable {base : Addr} {p : Children} {calls : CallWords} {s : State} {i : Site}

def compared (s : State) (a b : Addr) := (s.setPState (compareFlags a b)).advancePC
def selected (s : State) (a b pc : Addr) := (s.setPState (compareFlags a b)).setPC pc

theorem is_equal (a b : Addr) :
    ConditionHolds .EQ (compareFlags a b) = decide (a = b) := compare_zero a b

theorem is_different (a b : Addr) :
    ConditionHolds .NE (compareFlags a b) = decide (a ≠ b) := by
  change (!(compareFlags a b).z) = _
  rw [compare_zero]; simp

theorem is_higher (a b : Addr) :
    ConditionHolds .HI (compareFlags a b) = decide (b < a) := by
  change ((compareFlags a b).c && !(compareFlags a b).z) = _
  rw [compare_zero,compare_carry]
  apply Bool.eq_iff_iff.mpr
  simp [BitVec.lt_def, ← BitVec.toNat_inj]
  omega

def compareTrace (s : State) (r : BitVec 5) (n : BitVec 12) (cc : CondCode) (delta : Addr) :=
  [(s,Instr.addSubImm .W64 .SUBS .xzr (.gpr r) n false),
   (compared s (s.readReg64 (.gpr r)) (n.zeroExtend 64),Instr.bCond cc delta)]

theorem compare_branch (rel : Relocations base p calls) (start : Cursor base calls i s)
    (j k : Site) (r : BitVec 5) (n : BitVec 12) (cc : CondCode) (delta : Addr) (take : Bool)
    (cmp : (instructions base p)[i.val]! = .addSubImm .W64 .SUBS .xzr (.gpr r) n false)
    (branch : (instructions base p)[j.val]! = .bCond cc delta)
    (test : ConditionHolds cc (compareFlags (s.readReg64 (.gpr r)) (n.zeroExtend 64)) = take)
    (next : BitVec.ofNat 64 (4*i.val) + 4#64 = BitVec.ofNat 64 (4*j.val))
    (edge : BitVec.ofNat 64 (4*j.val) + (if take then delta else 4#64) = BitVec.ofNat 64 (4*k.val)) :
    let t := selected s (s.readReg64 (.gpr r)) (n.zeroExtend 64) (sitePC base k)
    Path base calls s (compareTrace s r n cc delta) t ∧ Cursor base calls k t := by
  let m := compared s (s.readReg64 (.gpr r)) (n.zeroExtend 64)
  let t := selected s (s.readReg64 (.gpr r)) (n.zeroExtend 64) (sitePC base k)
  have mid : Cursor base calls j m := by
    refine ⟨start.live,?_,start.image⟩
    change s.pc + 4#64 = _
    rw [start.pc,sitePC,BitVec.add_assoc,next]
    rfl
  have effect : (program base calls).evalInst (.bCond cc delta) m = t := by
    change (if ConditionHolds cc (compareFlags (s.readReg64 (.gpr r)) (n.zeroExtend 64))
      then m.setPC (m.pc + delta) else m.setPC (m.pc + 4#64)) = _
    rw [test,mid.pc,sitePC]
    cases take
    · change m.setPC (base + BitVec.ofNat 64 (4*j.val) + 4#64) = _
      rw [BitVec.add_assoc,show BitVec.ofNat 64 (4*j.val) + 4#64 = _ from edge]
      rfl
    · change m.setPC (base + BitVec.ofNat 64 (4*j.val) + delta) = _
      rw [BitVec.add_assoc,show BitVec.ofNat 64 (4*j.val) + delta = _ from edge]
      rfl
  exact ⟨start.more rel cmp rfl (mid.more rel branch effect (.done _)),start.live,rfl,start.image⟩

end Discv5.PacketEncode.ARM64
