import Proofs.Discv5ShellClockRISCV64LinuxSteps
import Proofs.Discv5ENREndpointRISCV64RAM

namespace Discv5.ShellClock.RISCV64.Linux

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ENREndpoint.RISCV64 (writeRAM virtualWrite8)
open Discv5.ShellNow.LinuxRISCV64 (ClockCompletion)

set_option linter.unusedSimpArgs false

theorem run_add (s : Machine) (dst src : GPR) (a : Address) (imm : BitVec 12)
    (known : src.read s = some a) :
    (executeScalar (.ITYPE (imm, .Regidx src.number, .Regidx dst.number, .ADDI))).run s =
      .ok (.Retire_Success ()) (dst.write s (a + imm.signExtend 64)) := by
  simp only [executeScalar, Discv5.ShellNow.LinuxRISCV64.executeScalar, execute_ITYPE, run_bind, run_pure,
    src.run_read s a known]
  exact (GPR.run_write s dst _ ▸ rfl)

theorem run_mv (s : Machine) (dst src : GPR) (a : Address) (known : src.read s = some a) :
    (executeScalar (.RTYPE (.Regidx src.number, .Regidx 0#5, .Regidx dst.number, .ADD))).run s =
      .ok (.Retire_Success ()) (dst.write s a) := by
  have zero : (rX_bits (.Regidx 0#5)).run s = .ok 0 s := GPR.run_read s .zero 0 rfl
  simp only [executeScalar, Discv5.ShellNow.LinuxRISCV64.executeScalar, execute_RTYPE, run_bind, run_pure,
    zero, src.run_read s a known, BitVec.zero_add, dst.run_write s _]
  exact congrArg (fun v => EStateM.Result.ok (ExecutionResult.Retire_Success ()) (dst.write s v))
    (BitVec.zero_add a)

theorem run_store {p : Placement} {initial s : Machine} (entry : Entry p initial)
    (live : Stable p (pc initial) initial s)
    (src dst : GPR) (value origin : Address) (imm : BitVec 12)
    (knownSrc : src.read s = some value) (knownDst : dst.read s = some origin)
    (loan : Span (frame (sp initial)) (origin + imm.signExtend 64) 8 ∨
      Span (tick (destination initial)) (origin + imm.signExtend 64) 8)
    (aligned : (origin + imm.signExtend 64).toNat % 8 = 0) :
    (executeScalar (.STORE (imm, .Regidx src.number, .Regidx dst.number, 8))).run s =
      .ok (.Retire_Success ()) (writeRAM s (p.backing (origin + imm.signExtend 64)) 8 value) := by
  let a := origin + imm.signExtend 64
  have grant := entry.boundary.store s live.1 a aligned loan
  have addr : (get_transformed_data_addr (.Regidx dst.number) (imm.signExtend 64) (.Store .Data) 8).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr a)) s := by
    simp only [get_transformed_data_addr, ext_data_get_addr, run_bind, run_pure, dst.run_read s _ knownDst,
      run_map, grant.unmasked, a]
  have native := virtualWrite8 grant aligned value
  have effect : (vmem_write (.Regidx dst.number) (imm.signExtend 64) 8 value (.Store .Data) false false false).run s =
      .ok (.Ok true) (writeRAM s (p.backing a) 8 value) := by
    simp only [EStateM.run] at addr native
    simp [vmem_write, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
      ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
      Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure, addr, native]
  have assertion : ((LeanRV64D.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb value ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 8) = value := by
    change (value.extractLsb' 0 64).setWidth 64 = _
    simp
  simp only [executeScalar, execute_STORE, run_bind, run_pure,
    show Int.toNat (8 : Int) = 8 from rfl, assertion,
    src.run_read s _ knownSrc, show sign_extend (m := 64) imm = imm.signExtend 64 from rfl]
  erw [low, effect]
  rfl

theorem run_load {p : Placement} {initial s : Machine} (entry : Entry p initial)
    (live : Stable p (pc initial) initial s)
    (dst : GPR) (origin : Address) (imm : BitVec 12)
    (known : GPR.stack.read s = some origin)
    (loan : Span (frame (sp initial)) (origin + imm.signExtend 64) 8)
    (aligned : (origin + imm.signExtend 64).toNat % 8 = 0) :
    (executeScalar (.LOAD (imm, .Regidx 2#5, .Regidx dst.number, false, 8))).run s =
      .ok (.Retire_Success ()) (dst.write s (mappedBytes (dataView p s) (origin + imm.signExtend 64) 8)) := by
  let a := origin + imm.signExtend 64
  have first : (frame (sp initial)).Contains a := by simpa [a] using loan 0 (by decide)
  have transformed : (get_transformed_data_addr (.Regidx 2#5) (imm.signExtend 64) (.Load .Data) 8).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr a)) s := by
    simp only [get_transformed_data_addr, ext_data_get_addr, run_bind, run_pure,
      show (rX_bits (.Regidx 2#5)).run s = .ok origin s from GPR.run_read s .stack origin known,
      run_map, entry.boundary.unmasked s live.1 a (Or.inl first), a]
  obtain ⟨status, mode, ms, mprv, translation⟩ := entry.boundary.dataProfile s live.1
  have user : s.regs.get? .cur_privilege = some .User :=
    (live.1.1.registers .cur_privilege rfl).trans entry.boundary.user
  have native := Discv5.IPLAN.RISCV64.word_vmem_from_RAM status mode ms mprv user translation
    (entry.boundary.read s live.1 a aligned (Or.inl loan)).ordinary aligned
  have readback : (vmem_read (.Regidx 2#5) (imm.signExtend 64) 8 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes (dataView p s) a 8)) s := by
    simp only [EStateM.run] at transformed native
    simp [vmem_read, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind,
      ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
      Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure, transformed, native]
  have assertion : (LeanRV64D.assert ((8 : Nat) ≤b Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29").run s = .ok () s := rfl
  simp only [executeScalar, Discv5.ShellNow.LinuxRISCV64.executeScalar, execute_LOAD, run_bind, assertion,
    show sign_extend (m := 64) imm = imm.signExtend 64 from rfl, show Int.toNat (8 : Int) = 8 from rfl]
  erw [readback]
  have extend (v : Address) : extend_value false v = v := by change v.signExtend 64 = v; simp
  simp only [run_bind, dst.run_write s _, run_pure, RETIRE_SUCCESS]
  exact congrArg (fun v => EStateM.Result.ok (ExecutionResult.Retire_Success ()) (dst.write s v)) (extend (mappedBytes (dataView p s) a 8))

theorem run_branch (s : Machine) (lhs rhs : GPR) (left right : Address)
    (knownLeft : lhs.read s = some left) (knownRight : rhs.read s = some right) (sense : Bool) (imm : BitVec 13) (current : Address)
    (atPC : s.regs.get? .PC = some current)
    (aligned : ((left == right) == sense) = true →
      Sail.BitVec.access (current + imm.signExtend 64) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (executeScalar (.BTYPE (imm, .Regidx rhs.number, .Regidx lhs.number, if sense then .BEQ else .BNE))).run s =
      .ok (.Retire_Success ())
        (if (left == right) == sense then put s .nextPC (current + imm.signExtend 64) else s) := by
  have off : sign_extend (m := 64) imm = imm.signExtend 64 := rfl
  have jump (take : ((left == right) == sense) = true) :=
    permit_jump s (current + imm.signExtend 64) (aligned take) compressed
  by_cases equal : left = right
  · cases sense
    · simp [executeScalar, Discv5.ShellNow.LinuxRISCV64.executeScalar, execute_BTYPE, run_bind, run_pure, equal, RETIRE_SUCCESS,
        lhs.run_read s _ knownLeft, rhs.run_read s _ knownRight]
    · have yes := jump (by simp [equal])
      simp [executeScalar, Discv5.ShellNow.LinuxRISCV64.executeScalar, execute_BTYPE, run_bind, run_pure, off, equal,
        lhs.run_read s _ knownLeft, rhs.run_read s _ knownRight, run_read s .PC current atPC, yes]
  · cases sense
    · have yes := jump (by simp [equal])
      simp [executeScalar, Discv5.ShellNow.LinuxRISCV64.executeScalar, execute_BTYPE, run_bind, run_pure, off, equal,
        lhs.run_read s _ knownLeft, rhs.run_read s _ knownRight, run_read s .PC current atPC, yes]
    · simp [executeScalar, Discv5.ShellNow.LinuxRISCV64.executeScalar, execute_BTYPE, run_bind, run_pure, equal, RETIRE_SUCCESS,
        lhs.run_read s _ knownLeft, rhs.run_read s _ knownRight]

end Discv5.ShellClock.RISCV64.Linux
