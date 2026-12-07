import Proofs.Discv5ShellEndpointLinuxRISCV64Scalar
import Models.Discv5ShellEndpointLinuxRISCV64Flow

namespace Discv5.ShellEndpoint.LinuxRISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine)

def storeEffect (place : Placement) (s : Machine) (access : Option Store) : Machine :=
  (access.map (Store.commit place s)).getD s

structure ScalarResult (place : Placement) (s after : Machine) (op : Local) (rf : Registers)
    (target : Address) : Prop where
  known : agrees after (op.update rf place.mapping)
  next : after.regs.get? .nextPC = some target
  memory : after.mem = (storeEffect place s (op.write rf)).mem
  kept : Kept s after

private theorem storeRegister (s : Machine) (rf : Registers) (known : agrees s rf)
    (dst : GPR) (v next : Address) (scratch : dst ≠ .ra ∧ dst ≠ .a1) (atNext : s.regs.get? .nextPC = some next) :
    agrees (dst.write s v) (setReg rf dst v) ∧
      (dst.write s v).regs.get? .nextPC = some next ∧ (dst.write s v).mem = s.mem ∧ Kept s (dst.write s v) :=
  ⟨agrees_write known dst v, (dst.next_write s v).trans atNext, dst.mem_write s v,
    dst.write_keeps s v scratch⟩

private theorem updateNext (s : Machine) (rf : Registers) (known : agrees s rf) (next : Address) :
    agrees (put s .nextPC next) rf ∧
      (put s .nextPC next).regs.get? .nextPC = some next ∧ (put s .nextPC next).mem = s.mem ∧ Kept s (put s .nextPC next) :=
  ⟨putNext_agrees known next, read_put s .nextPC next, rfl, put_keeps s .nextPC next rfl⟩

theorem native_scalar {place : Placement} {base p dst : Address} {initial s : Machine}
    (boundary : LinuxBoundary place base p dst initial) (live : Stable place base p initial s)
    (op : Local) (scratch : op.allowedDest) (rf : Registers) (known : agrees s rf) (cur next : Address)
    (atPC : s.regs.get? .PC = some cur) (atNext : s.regs.get? .nextPC = some next)
    (loan : ReadGranted p (op.read rf)) (out : WriteGranted dst (op.write rf))
    (aligned : Sail.BitVec.access (op.target rf cur next) 0 = 0#1) :
    ∃ after, (executeScalar op.lower).run s = .ok (.Retire_Success ()) after ∧
      ScalarResult place s after op rf (op.target rf cur next) := by
  cases op with
  | add dst src imm =>
    obtain ⟨a, b, c, d⟩ := storeRegister s rf known dst _ next scratch atNext
    exact ⟨_, run_add s rf known dst src imm, a, b, c, d⟩
  | mask dst src imm =>
    obtain ⟨a, b, c, d⟩ := storeRegister s rf known dst _ next scratch atNext
    exact ⟨_, run_mask s rf known dst src imm, a, b, c, d⟩
  | shift dst src amount left =>
    obtain ⟨a, b, c, d⟩ := storeRegister s rf known dst
      (if left then rf src <<< amount.toNat else rf src >>> amount.toNat) next scratch atNext
    exact ⟨_, run_shift s rf known dst src amount left, a, b, c, d⟩
  | bitOr dst lhs rhs =>
    obtain ⟨a, b, c, d⟩ := storeRegister s rf known dst (rf lhs ||| rf rhs) next scratch atNext
    exact ⟨_, run_bitOr s rf known dst lhs rhs, a, b, c, d⟩
  | upper dst imm =>
    obtain ⟨a, b, c, d⟩ := storeRegister s rf known dst ((imm ++ 0#12).signExtend 64) next scratch atNext
    exact ⟨_, run_upper s dst imm, a, b, c, d⟩
  | half dst src imm =>
    obtain ⟨a, b, c, d⟩ := storeRegister s rf known dst
      ((mappedBytes place.mapping (rf src + imm.signExtend 64) 2).zeroExtend 64) next scratch atNext
    exact ⟨_, run_half boundary live rf known dst src imm loan.2.2 loan.2.1, a, b, c, d⟩
  | dword dst src imm =>
    obtain ⟨a, b, c, d⟩ := storeRegister s rf known dst
      ((mappedBytes place.mapping (rf src + imm.signExtend 64) 4).zeroExtend 64) next scratch atNext
    exact ⟨_, run_dword boundary live rf known dst src imm loan.2.2 loan.2.1, a, b, c, d⟩
  | word dst src imm =>
    obtain ⟨a, b, c, d⟩ := storeRegister s rf known dst
      (mappedBytes place.mapping (rf src + imm.signExtend 64) 8) next scratch atNext
    exact ⟨_, run_word boundary live rf known dst src imm loan.2.2 loan.2.1, a, b, c, d⟩
  | storeDword src dst imm =>
    exact ⟨_, run_storeDword boundary live rf known src dst imm out.2.2 out.2.1, known, atNext, rfl, ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩⟩
  | storeWord src dst imm =>
    exact ⟨_, run_storeWord boundary live rf known src dst imm out.2.2 out.2.1, known, atNext, rfl, ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩⟩
  | branch lhs rhs sense off =>
    change Sail.BitVec.access
      (if (rf lhs == rf rhs) == sense then cur + off.signExtend 64 else next) 0 = 0#1 at aligned
    have alignedTaken (taken : ((rf lhs == rf rhs) == sense) = true) :
        Sail.BitVec.access (cur + off.signExtend 64) 0 = 0#1 := by
      rwa [if_pos taken] at aligned
    have executed := run_branch s rf known lhs rhs sense off cur atPC alignedTaken (boundary.profile s live).1
    let taken := ((rf lhs == rf rhs) == sense) = true
    let jumpTo := cur + off.signExtend 64
    refine ⟨if taken then put s .nextPC jumpTo else s, executed, ?_⟩
    change ScalarResult place s (if taken then put s .nextPC jumpTo else s) (.branch lhs rhs sense off) rf
      (if taken then jumpTo else next)
    by_cases condition : taken
    · rw [if_pos condition, if_pos condition]
      obtain ⟨a, b, c, d⟩ := updateNext s rf known jumpTo
      exact ⟨a, b, c, d⟩
    · rw [if_neg condition, if_neg condition]
      exact ⟨known, atNext, rfl, ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩⟩
  | jump off =>
    obtain ⟨a, b, c, d⟩ := updateNext s rf known (cur + off.signExtend 64)
    exact ⟨_, run_jump s off cur next atPC atNext aligned (boundary.profile s live).1, a, b, c, d⟩
  | returnToLink =>
    obtain ⟨a, b, c, d⟩ := updateNext s rf known (rf .ra)
    exact ⟨_, run_link_return s (rf .ra) next (known .ra) atNext aligned
      (boundary.profile s live).1 (boundary.profile s live).2, a, b, c, d⟩

end Discv5.ShellEndpoint.LinuxRISCV64
