import ImportedProofs.Discv5HashRISCV64.Spills
import Proofs.Discv5MsgFinishRISCV64Scalar

namespace Discv5.Hash.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site)
open Discv5.Bucket.RISCV64 (Access patchWord OrdinaryWordWrite)
open Discv5.MsgFinish.RISCV64 (Gpr)

set_option maxRecDepth 1000000

def argumentState (s : Machine) (base : Address) (site : Site) (dst : Gpr) (v : Address) : Machine :=
  put (dst.write (readyState s base site) v) .PC (fallingPC base site)

private theorem Gpr.read_nextPC (s : Machine) (g : Gpr) (next : Address) :
    g.read (put s .nextPC next) = g.read s := by
  cases g <;> first | rfl | exact read_put_other _ _ _ _ (by decide)

private theorem Gpr.write_nextPC (s : Machine) (g : Gpr) (value : Address) :
    (g.write s value).regs.get? .nextPC = s.regs.get? .nextPC := by
  cases g <;> first | rfl | exact read_put_other _ _ _ _ (by decide)

theorem write_argument {linked : LinkedImage} {s : Machine} {base value : Address} {site : Site}
    (member : site ∈ sites linked) (rights : FetchRights linked base s)
    (pc : s.regs.get? .PC = some (sitePC base site))
    (src dst : Gpr) (imm : BitVec 12)
    (shape : site.scalar = .ITYPE (imm, .Regidx src.number, .Regidx dst.number, .ADDI))
    (known : src.read s = some value) :
    LocalReplay linked base s [observeSite base s site]
      (argumentState s base site dst (value + imm.signExtend 64)) := by
  have read : src.read (readyState s base site) = some value := by
    rw [readyState, Gpr.read_nextPC]
    exact known
  have next : (dst.write (readyState s base site) (value + imm.signExtend 64)).regs.get? .nextPC =
      some (fallingPC base site) := by
    rw [Gpr.write_nextPC]
    exact read_put _ _ _
  exact addi_step member rights pc _ _ imm shape (src.run_read _ _ read) (dst.run_write _ _) next

theorem move_argument {linked : LinkedImage} {s : Machine} {base value : Address} {site : Site}
    (member : site ∈ sites linked) (rights : FetchRights linked base s)
    (pc : s.regs.get? .PC = some (sitePC base site))
    (src dst : Gpr) (shape : site.scalar = .RTYPE (.Regidx src.number, .Regidx 0, .Regidx dst.number, .ADD))
    (known : src.read s = some value) :
    LocalReplay linked base s [observeSite base s site] (argumentState s base site dst value) := by
  let ready := readyState s base site
  have readyRead : src.read ready = some value := by
    change src.read (readyState s base site) = some value
    rw [readyState, Gpr.read_nextPC]
    exact known
  have read := src.run_read ready value readyRead
  have write := dst.run_write ready value
  have zero : (rX_bits (.Regidx 0)).run ready = .ok 0#64 ready := rfl
  have executed : (Discv5.Bucket.RISCV64.executeScalar site.scalar).run ready =
      .ok (.Retire_Success ()) (dst.write ready value) := by
    rw [shape]
    change (execute_RTYPE (.Regidx src.number) (.Regidx 0) (.Regidx dst.number) .ADD).run ready = _
    simp only [execute_RTYPE, run_bind, zero, read, BitVec.zero_add, write, run_pure, RETIRE_SUCCESS]
  have next : (dst.write ready value).regs.get? .nextPC = some (fallingPC base site) := by
    rw [Gpr.write_nextPC]
    exact read_put _ _ _
  exact local_step member rights pc executed next

theorem write_stack_argument {linked : LinkedImage} {s : Machine} {base stack : Address} {site : Site}
    (member : site ∈ sites linked) (rights : FetchRights linked base s)
    (pc : s.regs.get? .PC = some (sitePC base site))
    (dst : Gpr) (imm : BitVec 12)
    (shape : site.scalar = .ITYPE (imm, .Regidx 2, .Regidx dst.number, .ADDI))
    (known : s.regs.get? .x2 = some stack) :
    LocalReplay linked base s [observeSite base s site]
      (argumentState s base site dst (stack + imm.signExtend 64)) := by
  let ready := readyState s base site
  have stackReady : ready.regs.get? .x2 = some stack :=
    (read_put_other _ _ _ _ (by decide)).trans known
  have read : (rX_bits (.Regidx 2)).run ready = .ok stack ready := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read ready .x2 stack stackReady]
  have next : (dst.write ready (stack + imm.signExtend 64)).regs.get? .nextPC =
      some (fallingPC base site) := by
    rw [Gpr.write_nextPC]
    exact read_put _ _ _
  exact addi_step member rights pc _ _ imm shape read (dst.run_write _ _) next

theorem write_header {linked : LinkedImage} {s : Machine} {base stack value physical : Address} {site : Site}
    (member : site ∈ sites linked) (rights : FetchRights linked base s)
    (pc : s.regs.get? .PC = some (sitePC base site))
    (src : Gpr) (imm : BitVec 12)
    (shape : site.scalar = .STORE (imm, .Regidx src.number, .Regidx 2, 8))
    (known : src.read s = some value) (pointer : s.regs.get? .x2 = some stack)
    (aligned : (stack + imm.signExtend 64).toNat % 8 = 0)
    (grant : OrdinaryWordWrite (readyState s base site) (stack + imm.signExtend 64) physical) :
    LocalReplay linked base s [observeSite base s site]
      (put (patchWord (readyState s base site) physical value) .PC (fallingPC base site)) := by
  have read : src.read (readyState s base site) = some value := by
    rw [readyState, Gpr.read_nextPC]
    exact known
  have stackReady : (readyState s base site).regs.get? .x2 = some stack :=
    (read_put_other _ _ _ _ (by decide)).trans pointer
  exact store_step member rights pc _ _ shape stackReady rfl aligned grant (src.run_read _ _ read)

end Discv5.Hash.RISCV64
