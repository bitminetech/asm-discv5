import Proofs.Discv5ShellSendRISCV64LinuxRegisters
import Proofs.Discv5ShellSendRISCV64LinuxFetch

namespace Discv5.ShellSend.RISCV64.Linux

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine Site)

set_option linter.unusedSimpArgs false

theorem runAddI (s : Machine) (rf : Registers) (known : agrees s rf)
    (dst src : GPR) (imm : BitVec 12) :
    (execute_ITYPE imm (r src.number) (r dst.number) .ADDI).run s =
      .ok (.Retire_Success ()) (dst.write s (rf src + imm.signExtend 64)) := by
  simp only [execute_ITYPE, run_bind, run_pure, src.runRead s _ (known src)]
  exact (GPR.runWrite s dst _ ▸ rfl)

theorem runAdd (s : Machine) (rf : Registers) (known : agrees s rf) (dst lhs rhs : GPR) :
    (execute_RTYPE (r rhs.number) (r lhs.number) (r dst.number) .ADD).run s =
      .ok (.Retire_Success ()) (dst.write s (rf lhs + rf rhs)) := by
  simp only [execute_RTYPE, run_bind, run_pure,
    lhs.runRead s _ (known lhs), rhs.runRead s _ (known rhs), dst.runWrite s _]
  rfl

theorem runSub (s : Machine) (rf : Registers) (known : agrees s rf) (dst lhs rhs : GPR) :
    (execute_RTYPE (r rhs.number) (r lhs.number) (r dst.number) .SUB).run s =
      .ok (.Retire_Success ()) (dst.write s (rf lhs - rf rhs)) := by
  simp only [execute_RTYPE, run_bind, run_pure,
    lhs.runRead s _ (known lhs), rhs.runRead s _ (known rhs), dst.runWrite s _]
  rfl

theorem runUpper (s : Machine) (dst : GPR) (imm : BitVec 20) :
    (execute_UTYPE imm (r dst.number) .LUI).run s =
      .ok (.Retire_Success ()) (dst.write s ((imm ++ 0#12).signExtend 64)) := by
  simp only [execute_UTYPE, run_bind, run_pure,
    show sign_extend (m := 64) (imm ++ 0#12) = (imm ++ 0#12).signExtend 64 from rfl,
    dst.runWrite s _]
  rfl

theorem runBranchEq (s : Machine) (rf : Registers) (known : agrees s rf)
    (lhs rhs : GPR) (sense : Bool) (imm : BitVec 13) (current : Address)
    (atPC : s.regs.get? .PC = some current)
    (aligned : ((rf lhs == rf rhs) == sense) = true →
      Sail.BitVec.access (current + imm.signExtend 64) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE imm (r rhs.number) (r lhs.number) (if sense then .BEQ else .BNE)).run s =
      .ok (.Retire_Success ())
        (if (rf lhs == rf rhs) == sense then put s .nextPC (current + imm.signExtend 64) else s) := by
  have off : sign_extend (m := 64) imm = imm.signExtend 64 := rfl
  have jump (take : ((rf lhs == rf rhs) == sense) = true) :=
    permit_jump s (current + imm.signExtend 64) (aligned take) compressed
  by_cases equal : rf lhs = rf rhs
  · cases sense
    · simp [execute_BTYPE, run_bind, run_pure, equal, RETIRE_SUCCESS,
        lhs.runRead s _ (known lhs), rhs.runRead s _ (known rhs)]
    · have yes := jump (by simp [equal])
      simp [execute_BTYPE, run_bind, run_pure, off, equal,
        lhs.runRead s _ (known lhs), rhs.runRead s _ (known rhs), run_read s .PC current atPC, yes]
  · cases sense
    · have yes := jump (by simp [equal])
      simp [execute_BTYPE, run_bind, run_pure, off, equal,
        lhs.runRead s _ (known lhs), rhs.runRead s _ (known rhs), run_read s .PC current atPC, yes]
    · simp [execute_BTYPE, run_bind, run_pure, equal, RETIRE_SUCCESS,
        lhs.runRead s _ (known lhs), rhs.runRead s _ (known rhs)]

theorem runBranchGeu (s : Machine) (rf : Registers) (known : agrees s rf)
    (lhs rhs : GPR) (imm : BitVec 13) (current : Address)
    (atPC : s.regs.get? .PC = some current)
    (aligned : (rf rhs).toNat ≤ (rf lhs).toNat →
      Sail.BitVec.access (current + imm.signExtend 64) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE imm (r rhs.number) (r lhs.number) .BGEU).run s =
      .ok (.Retire_Success ())
        (if (rf rhs).toNat ≤ (rf lhs).toNat then put s .nextPC (current + imm.signExtend 64) else s) := by
  have off : sign_extend (m := 64) imm = imm.signExtend 64 := rfl
  have order : zopz0zKzJ_u (rf lhs) (rf rhs) = decide ((rf rhs).toNat ≤ (rf lhs).toNat) := by
    apply Bool.eq_iff_iff.mpr
    simp [zopz0zKzJ_u, Sail.BitVec.toNatInt]
  simp only [execute_BTYPE, run_bind, lhs.runRead s _ (known lhs), rhs.runRead s _ (known rhs), off]
  rw [order]
  by_cases take : (rf rhs).toNat ≤ (rf lhs).toNat
  · simp only [take, if_true, decide_true, run_pure, run_bind, run_read s .PC current atPC,
      permit_jump s _ (aligned take) compressed]
  · simp [take, RETIRE_SUCCESS]

theorem runJump (s : Machine) (dst : GPR) (imm : BitVec 21) (current next : Address)
    (atPC : s.regs.get? .PC = some current) (atNext : s.regs.get? .nextPC = some next)
    (aligned : Sail.BitVec.access (current + imm.signExtend 64) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_JAL imm (r dst.number)).run s =
      .ok (.Retire_Success ()) (dst.write (put s .nextPC (current + imm.signExtend 64)) next) := by
  have jump := permit_jump s (current + imm.signExtend 64) aligned compressed
  simp only [execute_JAL, get_next_pc, run_bind, run_read s .nextPC next atNext,
    run_read s .PC current atPC, show sign_extend (m := 64) imm = imm.signExtend 64 from rfl, jump]
  rw [dst.runWrite]
  rfl

theorem scalarAt {site : Site} (listed : site ∈ sites) (s : Machine) :
    (executeNative site.instr).run s = (executeScalar site.scalar).run s := by
  have checked := scalar_at listed
  cases h : site.encoding with
  | base _ =>
    have base : site.instr = site.scalar := by simpa only [h] using checked
    simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at listed
    repeat' rcases listed with rfl | listed
    all_goals first | subst site | skip
    all_goals first | rfl | contradiction
  | compressed _ =>
    have expanded : expand site.instr = some (.ExecuteAs site.scalar) := by simpa only [h] using checked
    simp only [executeNative, expanded]

theorem retireSite {site : Site} (listed : site ∈ sites) {s updated : Machine}
    (current target : Address) (atPC : s.regs.get? .PC = some current)
    (effect : (executeScalar site.scalar).run
      (put s .nextPC (current + BitVec.ofNat 64 site.encoding.width)) =
        .ok (.Retire_Success ()) updated)
    (atNext : updated.regs.get? .nextPC = some target) :
    (retire site.encoding.width site.instr).run s = .ok true (put updated .PC target) := by
  have readPC : (get_arch_pc ()).run s = .ok current s := run_read s .PC current atPC
  simp only [retire, prepare, run_bind, readPC, run_next_pc]
  rw [scalarAt listed, effect]
  simp only [run_bind, run_tick _ _ atNext, run_pure]

end Discv5.ShellSend.RISCV64.Linux
