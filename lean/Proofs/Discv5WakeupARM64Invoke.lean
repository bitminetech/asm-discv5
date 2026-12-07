import Proofs.Discv5WakeupARM64Scan

namespace Discv5.Wakeup.ARM64

open Arm64 Discv5.Baseline
open Discv5.Action.ARM64 (sitePC site_advance writeAt)
open Discv5.Model.NodeCount.ARM64 (eval_constant eval_move write_same write_other)
open Discv5.Bucket.ARM64 (Access)

def plain (base : Address) (offset : Nat) : Access := ⟨sitePC base offset, none, none⟩

def callSetup (base : Address) (s : State) : State :=
  let a := writeAt s 0 (s.readReg64 (.gpr 28)) (sitePC base 29)
  let b := writeAt a 1 6 (sitePC base 30)
  writeAt b 2 24 (sitePC base 31)

def invoked (base : Address) (s : State) : State :=
  writeAt (callSetup base s) 30 (actionResume base) (actionPC base)

theorem invoke_action {base stop : Address} {s : State} (cursor : Cursor base stop 28 s) :
    Replay base stop s ([28, 29, 30, 31].map (plain base)) (invoked base s) ∧
      (invoked base s).pc = actionPC base ∧
      (invoked base s).readReg64 .lr = actionResume base ∧
      (invoked base s).readReg64 .x0 = s.readReg64 (.gpr 28) ∧
      (invoked base s).readReg64 .x1 = 6 ∧ (invoked base s).readReg64 .x2 = 24 ∧
      (invoked base s).readReg64 (.gpr 20) = s.readReg64 (.gpr 20) ∧
      (invoked base s).mem = s.mem ∧ ContextPreserved s (invoked base s) := by
  let a := writeAt s 0 (s.readReg64 (.gpr 28)) (sitePC base 29)
  let b := writeAt a 1 6 (sitePC base 30)
  let c := callSetup base s
  let after := invoked base s
  have ea : (program base).evalInst instructions[28]! s = a := by
    have step := eval_move s 0 28 (by decide)
    change (program base).evalInst instructions[28]! s = _
    refine step.trans ?_
    change writeAt s 0 _ (s.pc + 4#64) = _
    rw [cursor.here, site_advance]
    rfl
  have at29 : Cursor base stop 29 a := cursor.advance rfl rfl rfl
  have eb : (program base).evalInst instructions[29]! a = b := by
    refine (eval_constant a 1 6 (by decide)).trans ?_
    change writeAt a 1 6 (a.pc + 4#64) = _
    rw [at29.here, site_advance]
    rfl
  have at30 : Cursor base stop 30 b := at29.advance rfl rfl rfl
  have ec : (program base).evalInst instructions[30]! b = c := by
    refine (eval_constant b 2 24 (by decide)).trans ?_
    change writeAt b 2 24 (b.pc + 4#64) = _
    rw [at30.here, site_advance]
    rfl
  have at31 : Cursor base stop 31 c := at30.advance rfl rfl rfl
  have jump : (program base).evalInst instructions[31]! c = after := by
    change writeAt c 30 (c.pc + 4#64) (c.pc + (-12316#64)) = _
    rw [at31.here, site_advance]
    change writeAt c 30 (actionResume base) (sitePC base 31 + (-12316#64)) = _
    rw [action_target]
    rfl
  have ra := cursor.step ea (event:=plain base 28)
    (by change (⟨s.pc, none, none⟩ : Access) = _; rw [cursor.here]; rfl)
  have rb := at29.step eb (event:=plain base 29) rfl
  have rc := at30.step ec (event:=plain base 30) rfl
  have rd := at31.step jump (event:=plain base 31) rfl
  have preserve (r : BitVec 5) (r0 : r ≠ 0#5) (r1 : r ≠ 1#5) (r2 : r ≠ 2#5) (r30 : r ≠ 30#5) :
      after.readReg64 (.gpr r) = s.readReg64 (.gpr r) :=
    (write_other c 30 r (actionResume base) (actionPC base) r30).trans
      ((write_other b 2 r 24 (sitePC base 31) r2).trans
        ((write_other a 1 r 6 (sitePC base 30) r1).trans
          (write_other s 0 r _ (sitePC base 29) r0)))
  refine ⟨ra.append (rb.append (rc.append rd)), rfl, ?_, ?_, ?_, ?_, preserve 20 (by decide) (by decide) (by decide) (by decide), rfl, ⟨rfl,rfl,rfl,rfl⟩⟩
  · exact write_same c 30 (actionResume base) (actionPC base) (by decide)
  · exact (write_other c 30 0 _ _ (by decide)).trans
      ((write_other b 2 0 _ _ (by decide)).trans
        ((write_other a 1 0 _ _ (by decide)).trans (write_same s 0 _ _ (by decide))))
  · exact (write_other c 30 1 _ _ (by decide)).trans
      ((write_other b 2 1 _ _ (by decide)).trans (write_same a 1 _ _ (by decide)))
  · exact (write_other c 30 2 _ _ (by decide)).trans (write_same b 2 _ _ (by decide))

end Discv5.Wakeup.ARM64
