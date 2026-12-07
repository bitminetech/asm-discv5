import Proofs.Discv5LogDistanceRISCV64Fetch

set_option linter.unusedSimpArgs false

namespace Discv5.LogDistance.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Discv5.Baseline Discv5.RISCV64.LinuxRAM

theorem clear_index (s : Machine) :
    (execute_ITYPE 0 (.Regidx 0#5) (.Regidx 5#5) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x5 0#64) := rfl

theorem clear_result (s : Machine) :
    (execute_ITYPE 0 (.Regidx 0#5) (.Regidx 10#5) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x10 0#64) := rfl

theorem set_limit (s : Machine) :
    (execute_ITYPE 32 (.Regidx 0#5) (.Regidx 7#5) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x7 32#64) := rfl

theorem set_width (s : Machine) :
    (execute_ITYPE 31 (.Regidx 0#5) (.Regidx 7#5) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x7 31#64) := rfl


theorem left_addr (s : Machine) (a b : Address)
    (left : s.regs.get? .x10 = some a) (right : s.regs.get? .x5 = some b) :
    (execute_RTYPE (.Regidx 5#5) (.Regidx 10#5) (.Regidx 6#5) .ADD).run s =
      .ok (.Retire_Success ()) (put s .x6 (a + b)) := by
  have leftRead : (rX_bits (.Regidx 10#5)).run s = .ok a s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x10 a left]
  have rightRead : (rX_bits (.Regidx 5#5)).run s = .ok b s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x5 b right]
  simp only [execute_RTYPE, run_bind, leftRead, rightRead, run_pure]
  rfl

theorem right_addr (s : Machine) (a b : Address)
    (left : s.regs.get? .x11 = some a) (right : s.regs.get? .x5 = some b) :
    (execute_RTYPE (.Regidx 5#5) (.Regidx 11#5) (.Regidx 7#5) .ADD).run s =
      .ok (.Retire_Success ()) (put s .x7 (a + b)) := by
  have leftRead : (rX_bits (.Regidx 11#5)).run s = .ok a s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x11 a left]
  have rightRead : (rX_bits (.Regidx 5#5)).run s = .ok b s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x5 b right]
  simp only [execute_RTYPE, run_bind, leftRead, rightRead, run_pure]
  rfl

theorem byte_xor (s : Machine) (a b : Address)
    (left : s.regs.get? .x6 = some a) (right : s.regs.get? .x7 = some b) :
    (execute_RTYPE (.Regidx 7#5) (.Regidx 6#5) (.Regidx 6#5) .XOR).run s =
      .ok (.Retire_Success ()) (put s .x6 (a ^^^ b)) := by
  have leftRead : (rX_bits (.Regidx 6#5)).run s = .ok a s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x6 a left]
  have rightRead : (rX_bits (.Regidx 7#5)).run s = .ok b s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x7 b right]
  simp only [execute_RTYPE, run_bind, leftRead, rightRead, run_pure]
  rfl

theorem sub_index (s : Machine) (a b : Address)
    (left : s.regs.get? .x7 = some a) (right : s.regs.get? .x5 = some b) :
    (execute_RTYPE (.Regidx 5#5) (.Regidx 7#5) (.Regidx 7#5) .SUB).run s =
      .ok (.Retire_Success ()) (put s .x7 (a - b)) := by
  have leftRead : (rX_bits (.Regidx 7#5)).run s = .ok a s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x7 a left]
  have rightRead : (rX_bits (.Regidx 5#5)).run s = .ok b s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x5 b right]
  simp only [execute_RTYPE, run_bind, leftRead, rightRead, run_pure]
  rfl

theorem increment_index (s : Machine) (a : Address) (known : s.regs.get? .x5 = some a) :
    (execute_ITYPE 1 (.Regidx 5#5) (.Regidx 5#5) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x5 (a + 1#64)) := by
  have read : (rX_bits (.Regidx 5#5)).run s = .ok a s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x5 a known]
  simp only [execute_ITYPE, run_bind, read, run_pure]
  rfl

theorem increment_result (s : Machine) (a : Address) (known : s.regs.get? .x7 = some a) :
    (execute_ITYPE 1 (.Regidx 7#5) (.Regidx 7#5) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x7 (a + 1#64)) := by
  have read : (rX_bits (.Regidx 7#5)).run s = .ok a s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x7 a known]
  simp only [execute_ITYPE, run_bind, read, run_pure]
  rfl

theorem scale_width (s : Machine) (a : Address) (known : s.regs.get? .x7 = some a) :
    (execute_SHIFTIOP 3 (.Regidx 7#5) (.Regidx 7#5) .SLLI).run s =
      .ok (.Retire_Success ()) (put s .x7 (a <<< 3)) := by
  have read : (rX_bits (.Regidx 7#5)).run s = .ok a s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x7 a known]
  simp only [execute_SHIFTIOP, run_bind, read, run_pure]
  rfl

theorem shift_byte (s : Machine) (a : Address) (known : s.regs.get? .x6 = some a) :
    (execute_SHIFTIOP 1 (.Regidx 6#5) (.Regidx 6#5) .SRLI).run s =
      .ok (.Retire_Success ()) (put s .x6 (a >>> 1)) := by
  have read : (rX_bits (.Regidx 6#5)).run s = .ok a s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x6 a known]
  simp only [execute_SHIFTIOP, run_bind, read, run_pure]
  rfl

theorem move_result (s : Machine) (a : Address) (known : s.regs.get? .x7 = some a) :
    (execute_RTYPE (.Regidx 7#5) (.Regidx 0#5) (.Regidx 10#5) .ADD).run s =
      .ok (.Retire_Success ()) (put s .x10 a) := by
  have zero : (rX_bits (.Regidx 0#5)).run s = .ok 0#64 s := rfl
  have read : (rX_bits (.Regidx 7#5)).run s = .ok a s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x7 a known]
  simp only [execute_RTYPE, run_bind, zero, read, run_pure, BitVec.zero_add]
  rfl

theorem branch_nonzero (s : Machine) (pc value : Address) (offset : BitVec 13)
    (atPC : s.regs.get? .PC = some pc) (known : s.regs.get? .x6 = some value)
    (aligned : Sail.BitVec.access (pc + sign_extend (m := 64) offset) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE offset (.Regidx 0#5) (.Regidx 6#5) .BNE).run s =
      .ok (.Retire_Success ()) (if value = 0#64 then s
        else put s .nextPC (pc + sign_extend (m := 64) offset)) := by
  have read : (rX_bits (.Regidx 6#5)).run s = .ok value s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x6 value known]
  have zero : (rX_bits (.Regidx 0#5)).run s = .ok 0#64 s := rfl
  have branch := permit_jump s _ aligned compressed
  by_cases take : value = 0#64 <;>
    simp [execute_BTYPE, run_bind, run_pure, run_read s .PC pc atPC, read, zero, RETIRE_SUCCESS,
      take, branch]

theorem branch_lt (s : Machine) (pc value max : Address) (offset : BitVec 13)
    (atPC : s.regs.get? .PC = some pc) (index : s.regs.get? .x5 = some value)
    (limit : s.regs.get? .x7 = some max)
    (aligned : Sail.BitVec.access (pc + sign_extend (m := 64) offset) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE offset (.Regidx 7#5) (.Regidx 5#5) .BLTU).run s =
      .ok (.Retire_Success ()) (if value.toNat < max.toNat
        then put s .nextPC (pc + sign_extend (m := 64) offset) else s) := by
  have read1 : (rX_bits (.Regidx 5#5)).run s = .ok value s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x5 value index]
  have read2 : (rX_bits (.Regidx 7#5)).run s = .ok max s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x7 max limit]
  have branch := permit_jump s _ aligned compressed
  by_cases take : value.toNat < max.toNat <;>
    simp [execute_BTYPE, run_bind, run_pure, run_read s .PC pc atPC, read1, read2, RETIRE_SUCCESS,
      zopz0zI_u, Sail.BitVec.toNatInt, BitVec.ult, take, branch]


theorem execute_load_byte_x6 (m : Machine) (byte : BitVec 8)
    (read : (vmem_read (.Regidx 6#5) 0#64 1 (.Load .Data) false false false).run m =
      .ok (.Ok byte) m) :
    (execute_LOAD 0 (.Regidx 6#5) (.Regidx 6#5) true 1).run m =
      .ok (.Retire_Success ()) { m with regs := m.regs.insert .x6 (byte.zeroExtend 64) } := by
  simp only [execute_LOAD]
  have read' : (vmem_read (.Regidx 6#5) (sign_extend (m := 64) (0 : BitVec 12))
      1 (.Load .Data) false false false).run m = .ok (.Ok byte) m := read
  have assertion : ((assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run m = .ok () m := rfl
  simp only [run_bind, assertion, read']
  rfl


theorem run_byte_x6 {mapping : LinuxMapping} {initial s : Machine} {base address : Address} {loanRegion : Region}
    (platform : LinuxBoundary mapping initial (textRegion base) loanRegion) (env : EnvironmentSame initial s)
    (known : s.regs.get? .x6 = some address) (loan : loanRegion.Contains address) :
    (execute_LOAD 0 (.Regidx 6#5) (.Regidx 6#5) true 1).run s =
      .ok (.Retire_Success ()) (put s .x6 ((mapping.byteAt address).zeroExtend 64)) := by
  have read : (rX_bits (.Regidx 6#5)).run s = .ok address s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x6 address known]
  have source : (get_transformed_data_addr (.Regidx 6#5) 0#64 (.Load .Data) 1).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr address)) s := by
    simp only [get_transformed_data_addr, ext_data_get_addr, run_bind, run_pure, read,
      run_map, BitVec.add_zero, platform.addressUnmasked s env address loan]
  obtain ⟨status, mode, atStatus, mp, satp⟩ := platform.dataProfile s env
  have user : s.regs.get? .cur_privilege = some .User :=
    (env.protectedRegisters .cur_privilege rfl).trans platform.user
  have mappedRead := byte_vmem_from_RAM status mode atStatus mp user satp (platform.inputRAM s env address loan)
  have vm : (vmem_read (.Regidx 6#5) 0#64 1 (.Load .Data) false false false).run s =
      .ok (.Ok (mapping.byteAt address)) s := by
    simp only [EStateM.run] at source mappedRead
    simp [vmem_read, SailME.run, PreSail.PreSailME.run, ExceptT.run, ExceptT.mk,
      ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
      MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
      pure, EStateM.pure, source, mappedRead]
  exact execute_load_byte_x6 s (mapping.byteAt address) vm

theorem execute_load_byte_x7 (m : Machine) (byte : BitVec 8)
    (read : (vmem_read (.Regidx 7#5) 0#64 1 (.Load .Data) false false false).run m =
      .ok (.Ok byte) m) :
    (execute_LOAD 0 (.Regidx 7#5) (.Regidx 7#5) true 1).run m =
      .ok (.Retire_Success ()) { m with regs := m.regs.insert .x7 (byte.zeroExtend 64) } := by
  simp only [execute_LOAD]
  have read' : (vmem_read (.Regidx 7#5) (sign_extend (m := 64) (0 : BitVec 12))
      1 (.Load .Data) false false false).run m = .ok (.Ok byte) m := read
  have assertion : ((assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run m = .ok () m := rfl
  simp only [run_bind, assertion, read']
  rfl


theorem run_byte_x7 {mapping : LinuxMapping} {initial s : Machine} {base address : Address} {loanRegion : Region}
    (platform : LinuxBoundary mapping initial (textRegion base) loanRegion) (env : EnvironmentSame initial s)
    (known : s.regs.get? .x7 = some address) (loan : loanRegion.Contains address) :
    (execute_LOAD 0 (.Regidx 7#5) (.Regidx 7#5) true 1).run s =
      .ok (.Retire_Success ()) (put s .x7 ((mapping.byteAt address).zeroExtend 64)) := by
  have read : (rX_bits (.Regidx 7#5)).run s = .ok address s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x7 address known]
  have source : (get_transformed_data_addr (.Regidx 7#5) 0#64 (.Load .Data) 1).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr address)) s := by
    simp only [get_transformed_data_addr, ext_data_get_addr, run_bind, run_pure, read,
      run_map, BitVec.add_zero, platform.addressUnmasked s env address loan]
  obtain ⟨status, mode, atStatus, mp, satp⟩ := platform.dataProfile s env
  have user : s.regs.get? .cur_privilege = some .User :=
    (env.protectedRegisters .cur_privilege rfl).trans platform.user
  have mappedRead := byte_vmem_from_RAM status mode atStatus mp user satp (platform.inputRAM s env address loan)
  have vm : (vmem_read (.Regidx 7#5) 0#64 1 (.Load .Data) false false false).run s =
      .ok (.Ok (mapping.byteAt address)) s := by
    simp only [EStateM.run] at source mappedRead
    simp [vmem_read, SailME.run, PreSail.PreSailME.run, ExceptT.run, ExceptT.mk,
      ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
      MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
      pure, EStateM.pure, source, mappedRead]
  exact execute_load_byte_x7 s (mapping.byteAt address) vm

end Discv5.LogDistance.RISCV64
