import Proofs.Discv5LookupDistancesRISCV64Scalar
import Proofs.Discv5LookupDistancesRISCV64Return

namespace Discv5.LookupDistances.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement add_immediate)

def ScalarReg.machineWrite (r : ScalarReg) (s : Machine) (v : Address) : Machine :=
  match r with
  | .zero => s
  | .t0 => put s .x5 v | .t1 => put s .x6 v | .s1 => put s .x9 v
  | .a0 => put s .x10 v | .a1 => put s .x11 v | .a7 => put s .x17 v
  | .s2 => put s .x18 v | .s3 => put s .x19 v | .s4 => put s .x20 v

theorem ScalarReg.read_native (r : ScalarReg) (s : Machine) (word : Address)
    (known : r.machineRead s = some word) :
    (rX_bits r.regidx).run s = .ok word s := by
  cases r <;> simp only [ScalarReg.machineRead] at known
  · have eq : 0#64 = word := Option.some.inj known
    subst word
    rfl
  all_goals
    simp [ScalarReg.regidx, ScalarReg.number, rX_bits, rX, Sail.BitVec.toNatInt,
      regval_from_reg]
  case t0 => exact run_read s .x5 word known
  case t1 => exact run_read s .x6 word known
  case s1 => exact run_read s .x9 word known
  case a0 => exact run_read s .x10 word known
  case a1 => exact run_read s .x11 word known
  case a7 => exact run_read s .x17 word known
  case s2 => exact run_read s .x18 word known
  case s3 => exact run_read s .x19 word known
  case s4 => exact run_read s .x20 word known

theorem ScalarReg.write_native (r : ScalarReg) (s : Machine) (word : Address) :
    (wX_bits r.regidx word).run s = .ok () (r.machineWrite s word) := by
  cases r <;> rfl

theorem Frame.write_scalar {p : Placement} {s t : Machine} (frame : Frame p s t)
    (r : ScalarReg) (word : Address) : Frame p s (r.machineWrite t word) := by
  cases r
  · exact frame
  · exact frame.put .x5 word rfl
  · exact frame.put .x6 word rfl
  · exact frame.put .x9 word rfl
  · exact frame.put .x10 word rfl
  · exact frame.put .x11 word rfl
  · exact frame.put .x17 word rfl
  · exact frame.put .x18 word rfl
  · exact frame.put .x19 word rfl
  · exact frame.put .x20 word rfl

theorem ScalarReg.read_nextPC (r : ScalarReg) (s : Machine) (pc : Address) :
    r.machineRead (put s .nextPC pc) = r.machineRead s := by
  cases r <;> first | rfl | exact read_put_other _ _ _ _ (by decide)

theorem ScalarReg.read_PC (r : ScalarReg) (s : Machine) (pc : Address) :
    r.machineRead (put s .PC pc) = r.machineRead s := by
  cases r <;> first | rfl | exact read_put_other _ _ _ _ (by decide)

theorem ScalarReg.write_nextPC (r : ScalarReg) (s : Machine) (word : Address) :
    (r.machineWrite s word).regs.get? .nextPC = s.regs.get? .nextPC := by
  cases r <;> first | rfl | exact read_put_other _ _ _ _ (by decide)

theorem ScalarReg.write_SP (r : ScalarReg) (s : Machine) (word : Address) :
    (r.machineWrite s word).regs.get? .x2 = s.regs.get? .x2 := by
  cases r <;> first | rfl | exact read_put_other _ _ _ _ (by decide)

theorem ScalarReg.write_memory (r : ScalarReg) (s : Machine) (word : Address) :
    (r.machineWrite s word).mem = s.mem := by cases r <;> rfl

theorem ScalarReg.read_same {r : ScalarReg} (writable : r ≠ .zero) (s : Machine) (word : Address) :
    r.machineRead (r.machineWrite s word) = some word := by
  cases r <;> first | contradiction | exact read_put _ _ _

theorem ScalarReg.read_other {r dst : ScalarReg} (apart : r ≠ dst) (s : Machine) (word : Address) :
    r.machineRead (dst.machineWrite s word) = r.machineRead s := by
  cases r <;> cases dst <;> first | rfl | contradiction | exact read_put_other _ _ _ _ (by decide)

theorem native_addImmediate (s : Machine) (dst src : ScalarReg) (imm : BitVec 12) (v : Address)
    (known : src.machineRead s = some v) :
    (executeScalar (.ITYPE (imm, src.regidx, dst.regidx, .ADDI))).run s =
      .ok (.Retire_Success ()) (dst.machineWrite s (v + imm.signExtend 64)) :=
  add_immediate imm src.regidx dst.regidx v (src.read_native s v known) (dst.write_native s _)

theorem native_binary (s : Machine) (dst left right : ScalarReg) (op : rop) (x y result : Address)
    (leftKnown : left.machineRead s = some x) (rightKnown : right.machineRead s = some y)
    (evaluated : binaryValue op x y = some result) :
    (executeScalar (.RTYPE (right.regidx, left.regidx, dst.regidx, op))).run s =
      .ok (.Retire_Success ()) (dst.machineWrite s result) := by
  have first := left.read_native s x leftKnown
  have second := right.read_native s y rightKnown
  cases op <;> simp only [binaryValue, reduceCtorEq, Option.some.injEq] at evaluated
  all_goals
    subst result
    simp only [executeScalar, execute_RTYPE, run_bind, run_pure, first, second,
      ScalarReg.write_native, RETIRE_SUCCESS]
    try rfl

theorem native_move (s : Machine) (dst src : ScalarReg) (v : Address)
    (known : src.machineRead s = some v) :
    (executeScalar (.RTYPE (src.regidx, .Regidx 0, dst.regidx, .ADD))).run s =
      .ok (.Retire_Success ()) (dst.machineWrite s v) := by
  have result : binaryValue .ADD 0 v = some v := by simp [binaryValue]
  exact native_binary s dst .zero src .ADD 0 v v rfl known result

theorem native_shift (s : Machine) (dst src : ScalarReg) (shift : BitVec 6) (word : Address)
    (read : src.machineRead s = some word) :
    (executeScalar (.SHIFTIOP (shift, src.regidx, dst.regidx, .SLLI))).run s =
      .ok (.Retire_Success ()) (dst.machineWrite s (immediateShift word shift)) := by
  simp only [executeScalar, execute_SHIFTIOP, run_bind, run_pure, src.read_native s word read,
    immediateShift, ScalarReg.write_native, RETIRE_SUCCESS]
  try rfl

theorem native_branch (s : Machine) (left right : ScalarReg) (op : bop) (delta : BitVec 13)
    (pc x y : Address) (taken : Bool) (atPC : s.regs.get? .PC = some pc)
    (leftKnown : left.machineRead s = some x) (rightKnown : right.machineRead s = some y)
    (decision : branchTaken op x y = some taken)
    (aligned : Sail.BitVec.access (pc + delta.signExtend 64) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (executeScalar (.BTYPE (delta, right.regidx, left.regidx, op))).run s =
      .ok (.Retire_Success ()) (if taken then put s .nextPC (pc + delta.signExtend 64) else s) := by
  have l := left.read_native s x leftKnown
  have r := right.read_native s y rightKnown
  have displacement : sign_extend (m := 64) delta = delta.signExtend 64 := rfl
  have jump := permit_jump s _ aligned compressed
  cases op <;> simp only [branchTaken, reduceCtorEq, Option.some.injEq] at decision
  all_goals
    subst taken
    split <;> rename_i choice
    all_goals simp only [executeScalar, Discv5.Bucket.RISCV64.executeScalar,
      Discv5.LogDistance.RISCV64.executeScalar, execute_BTYPE, run_bind, run_pure, l, r,
      choice, if_true, RETIRE_SUCCESS, run_read s .PC pc atPC, displacement, jump]
    all_goals try rfl

theorem native_jump (s : Machine) (delta : BitVec 21) (pc fall : Address)
    (atPC : s.regs.get? .PC = some pc) (atNext : s.regs.get? .nextPC = some fall)
    (aligned : Sail.BitVec.access (pc + delta.signExtend 64) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (executeScalar (.JAL (delta, .Regidx 0))).run s =
      .ok (.Retire_Success ()) (put s .nextPC (pc + delta.signExtend 64)) := by
  have displacement : sign_extend (m := 64) delta = delta.signExtend 64 := rfl
  simp only [executeScalar, Discv5.Bucket.RISCV64.executeScalar, Discv5.LogDistance.RISCV64.executeScalar,
    execute_JAL, get_next_pc, run_bind, run_read s .nextPC fall atNext, run_read s .PC pc atPC,
    displacement, permit_jump s _ aligned compressed]
  rfl

end Discv5.LookupDistances.RISCV64
