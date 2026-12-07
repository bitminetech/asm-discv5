import Proofs.Discv5ShellNowLinuxRISCV64Registers
import Proofs.Discv5IPLANRISCV64RAM
import Proofs.Discv5ENRTextDecodeRISCV64Arithmetic

namespace Discv5.ShellNow.LinuxRISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine)

set_option linter.unusedSimpArgs false

theorem run_add (s : Machine) (rf : Registers) (known : agrees s rf)
    (dst src : GPR) (imm : BitVec 12) :
    (executeScalar (.ITYPE (imm, .Regidx src.number, .Regidx dst.number, .ADDI))).run s =
      .ok (.Retire_Success ()) (dst.write s (rf src + imm.signExtend 64)) := by
  simp only [executeScalar, execute_ITYPE, run_bind, run_pure,
    src.run_read s _ (known src)]
  exact (GPR.run_write s dst _ ▸ rfl)

theorem run_binaryAdd (s : Machine) (rf : Registers) (known : agrees s rf) (dst lhs rhs : GPR) :
    (executeScalar (.RTYPE (.Regidx rhs.number, .Regidx lhs.number, .Regidx dst.number, .ADD))).run s =
      .ok (.Retire_Success ()) (dst.write s (rf lhs + rf rhs)) := by
  simp only [executeScalar, execute_RTYPE, run_bind, run_pure,
    lhs.run_read s _ (known lhs), rhs.run_read s _ (known rhs), dst.run_write s _]
  rfl

theorem run_upper (s : Machine) (dst : GPR) (imm : BitVec 20) :
    (executeScalar (.UTYPE (imm, .Regidx dst.number, .LUI))).run s =
      .ok (.Retire_Success ()) (dst.write s ((imm ++ 0#12).signExtend 64)) := by
  simp only [executeScalar, execute_UTYPE, run_bind, run_pure,
    show sign_extend (m := 64) (imm ++ 0#12) = (imm ++ 0#12).signExtend 64 from rfl,
    dst.run_write s _]
  rfl

theorem run_branch (s : Machine) (rf : Registers) (known : agrees s rf)
    (lhs rhs : GPR) (sense : Bool) (imm : BitVec 13) (current : Address)
    (atPC : s.regs.get? .PC = some current)
    (aligned : ((rf lhs == rf rhs) == sense) = true →
      Sail.BitVec.access (current + imm.signExtend 64) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (executeScalar (.BTYPE (imm, .Regidx rhs.number, .Regidx lhs.number, if sense then .BEQ else .BNE))).run s =
      .ok (.Retire_Success ())
        (if (rf lhs == rf rhs) == sense then put s .nextPC (current + imm.signExtend 64) else s) := by
  have off : sign_extend (m := 64) imm = imm.signExtend 64 := rfl
  have jump (take : ((rf lhs == rf rhs) == sense) = true) :=
    permit_jump s (current + imm.signExtend 64) (aligned take) compressed
  by_cases equal : rf lhs = rf rhs
  · cases sense
    · simp [executeScalar, execute_BTYPE, run_bind, run_pure, equal, RETIRE_SUCCESS,
        lhs.run_read s _ (known lhs), rhs.run_read s _ (known rhs)]
    · have yes := jump (by simp [equal])
      simp [executeScalar, execute_BTYPE, run_bind, run_pure, off, equal,
        lhs.run_read s _ (known lhs), rhs.run_read s _ (known rhs), run_read s .PC current atPC, yes]
  · cases sense
    · have yes := jump (by simp [equal])
      simp [executeScalar, execute_BTYPE, run_bind, run_pure, off, equal,
        lhs.run_read s _ (known lhs), rhs.run_read s _ (known rhs), run_read s .PC current atPC, yes]
    · simp [executeScalar, execute_BTYPE, run_bind, run_pure, equal, RETIRE_SUCCESS,
        lhs.run_read s _ (known lhs), rhs.run_read s _ (known rhs)]

private theorem read_mapped {place : Placement} {initial s : Machine} {base stack : Address}
    (platform : LinuxRAMBoundary place base stack initial) (stable : Stable place base initial s)
    (src : GPR) (origin : Address) (known : src.read s = some origin) (off : Address)
    (loan : Span (timespec stack) (origin + off) 8)
    (alignment : (origin + off).toNat % 8 = 0) :
    (vmem_read (.Regidx src.number) off 8 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes (stackView place s) (origin + off) 8)) s := by
  have first : (timespec stack).Contains (origin + off) := by
    simpa only [BitVec.add_zero] using loan 0 (by decide)
  have source : (get_transformed_data_addr (.Regidx src.number) off (.Load .Data) 8).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr (origin + off))) s := by
    simp only [get_transformed_data_addr, ext_data_get_addr, run_bind, run_pure, src.run_read s _ known,
      run_map, platform.unmasked s stable _ first]
  obtain ⟨status, mode, atStatus, mprv, translation⟩ := platform.dataProfile s stable
  have user : s.regs.get? .cur_privilege = some .User :=
    (stable.1.registers .cur_privilege rfl).trans platform.user
  have ram := (platform.stackRAM s stable _ loan alignment).ordinary
  have nativeRead : (vmem_read_addr (.Virtaddr (origin + off)) 8 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes (stackView place s) (origin + off) 8)) s := by
    exact Discv5.IPLAN.RISCV64.word_vmem_from_RAM status mode atStatus mprv user translation ram alignment
  simp only [EStateM.run] at source nativeRead
  simp [vmem_read, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, source, nativeRead]

theorem run_word {place : Placement} {initial s : Machine} {base stack : Address}
    (platform : LinuxRAMBoundary place base stack initial) (stable : Stable place base initial s)
    (rf : Registers) (known : agrees s rf) (dst src : GPR) (imm : BitVec 12)
    (loan : Span (timespec stack) (rf src + imm.signExtend 64) 8)
    (aligned : (rf src + imm.signExtend 64).toNat % 8 = 0) :
    (executeScalar (.LOAD (imm, .Regidx src.number, .Regidx dst.number, false, 8))).run s =
      .ok (.Retire_Success ()) (dst.write s (mappedBytes (stackView place s) (rf src + imm.signExtend 64) 8)) := by
  have ram := read_mapped platform stable src (rf src) (known src) (imm.signExtend 64) loan
    aligned
  have limit : (LeanRV64D.assert ((8 : Nat) ≤b Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29").run s = .ok () s := rfl
  simp only [executeScalar, execute_LOAD, run_bind, limit,
    show sign_extend (m := 64) imm = imm.signExtend 64 from rfl, show Int.toNat (8 : Int) = 8 from rfl]
  rw [show (vmem_read (.Regidx src.number) (imm.signExtend 64) (Int.toNat (8 : Int))
    (.Load .Data) false false false).run s = _ from ram]
  dsimp only [run_bind]
  have data (value : BitVec 64) : extend_value false value = value := by
    change value.signExtend 64 = value
    simp
  let value : BitVec 64 := mappedBytes (stackView place s) (rf src + imm.signExtend 64) 8
  have committed : (wX_bits (.Regidx dst.number) (extend_value false value)).run s =
      .ok () (dst.write s value) := by rw [data]; exact dst.run_write s _
  have effect : ((wX_bits (.Regidx dst.number) (extend_value false value) >>= fun _ =>
      pure RETIRE_SUCCESS) : SailM ExecutionResult).run s =
      .ok (.Retire_Success ()) (dst.write s value) := by
    simp only [run_bind, committed, run_pure, RETIRE_SUCCESS]
  simpa only [value] using effect

theorem run_mul (s : Machine) (rf : Registers) (known : agrees s rf) (dst lhs rhs : GPR) :
    (executeScalar (.MUL (.Regidx rhs.number, .Regidx lhs.number, .Regidx dst.number, lowProduct))).run s =
      .ok (.Retire_Success ()) (dst.write s (rf lhs * rf rhs)) :=
  Discv5.ENRTextDecode.RISCV64.mul_execute _ _ _ _ _ (lhs.run_read s _ (known lhs))
    (rhs.run_read s _ (known rhs)) (dst.run_write s _)

theorem run_divu_million (s : Machine) (rf : Registers) (known : agrees s rf) (dst lhs rhs : GPR)
    (divisor : rf rhs = 1000000#64) :
    (executeScalar (.DIV (.Regidx rhs.number, .Regidx lhs.number, .Regidx dst.number, true))).run s =
      .ok (.Retire_Success ()) (dst.write s (BitVec.ofNat 64 ((rf lhs).toNat / 1000000))) := by
  have nonzero : (Sail.BitVec.toNatInt 1000000#64 == 0) = false := rfl
  simp only [executeScalar, execute_DIV, run_bind, run_pure, lhs.run_read s _ (known lhs),
    rhs.run_read s _ (known rhs), divisor, Bool.true_eq, if_true, Functions.not, nonzero,
    Bool.not_true, Bool.false_and, Bool.false_eq_true, if_false]
  have quotient (a : Address) : to_bits_truncate (l := 64)
      (Int.tdiv (Sail.BitVec.toNatInt a) (Sail.BitVec.toNatInt 1000000#64)) =
      BitVec.ofNat 64 (a.toNat / 1000000) := by
    unfold to_bits_truncate Sail.get_slice_int
    let q := a.toNat / 1000000
    change (BitVec.ofInt 65 (q : Int)).extractLsb' 0 64 = BitVec.ofNat 64 q
    rw [BitVec.ofInt_natCast, ← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
    simp
  rw [quotient, dst.run_write s _]
  rfl

end Discv5.ShellNow.LinuxRISCV64
