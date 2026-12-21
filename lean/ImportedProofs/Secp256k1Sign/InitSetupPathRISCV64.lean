import ImportedProofs.Secp256k1Sign.InitFlagPathRISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.LogDistance.RISCV64 (Site)
open Discv5.RecordBuild.RISCV64 (ordinary StepOp Follows AccessReady projectAt expectedAt execute)
open Discv5.Reseed.RISCV64 (step_preserves_permission)

set_option maxRecDepth 54000
set_option maxHeartbeats 6000000

variable {l : LinkLayout} {base : Addr} {s : CPU}

structure LimitRights (m : Memory) (q p : Addr) : Prop where
  read : ∀ i ∈ [32,112,120,128,136,144], (Access.read (q + i) .double).permitted m = true
  write : (Access.write (p + 104) .double).permitted m = true
  limit : ∀ i ∈ [0,8,16,24,32], (Access.write (p + 2056 + i) .double).permitted m = true

theorem eval_permit (s : CPU) (ops : List Instruction) {a : Access} (perm : a.permitted s.mem = true) :
    a.permitted (evalOps s ops).mem = true := by
  induction ops generalizing s with
  | nil => exact perm
  | cons i ops ih => exact ih _ (step_preserves_permission i s a perm)

theorem LimitRights.next {q p : Addr} (h : LimitRights s.mem q p) (ops : List Instruction) :
    LimitRights (evalOps s ops).mem q p :=
  ⟨fun i hi => eval_permit _ _ (h.read i hi),eval_permit _ _ h.write,
    fun i hi => eval_permit _ _ (h.limit i hi)⟩

theorem setup_data (s : CPU) :
    Reseed.RISCV64.dataTrace copyLimits s =
      [Access.read (s.reg 9 + 32) .double,Access.write (s.reg 18 + 104) .double,
       Access.read (s.reg 9 + 112) .double,Access.write (s.reg 18 + 2056 + 0) .double,
       Access.read (s.reg 9 + 120) .double,Access.write (s.reg 18 + 2056 + 8) .double] := by
  simp (config := {decide := true}) [Reseed.RISCV64.dataTrace,copyLimits,Instruction.step,
    CPU.advance,CPU.put,CPU.reg,CPU.write,Op.accesses,BitVec.add_assoc]

theorem setup_path (installed : Installed l base s) (start : s.pc = base + 106)
    (h : LimitRights s.mem (s.reg 9) (s.reg 18)) :
    LogicalLocalPath l base s (((sites l).drop 40).take 9) (evalOps s copyLimits) := by
  refine ending_path (off := 106) (ops := copyLimits) installed start (slice_inside _ _ _)
    (by cases l <;> rfl) (by cases l <;> rfl) ?_
  rw [setup_data]
  intro a member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl
  · exact h.read 32 (by simp)
  · exact h.write
  · exact h.read 112 (by simp)
  · exact h.limit 0 (by simp)
  · exact h.read 120 (by simp)
  · exact h.limit 8 (by simp)

end Discv5.Init.RISCV64
