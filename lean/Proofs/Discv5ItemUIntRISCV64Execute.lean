import Proofs.Discv5ItemUIntRISCV64Fetch
import Proofs.Discv5ItemUIntRISCV64Data

set_option linter.unusedSimpArgs false

namespace Discv5.ItemUInt.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

theorem run_clear_status (s : Machine) :
    (execute_ITYPE 0 (.Regidx 0) (.Regidx 11) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x11 0#64) := rfl

theorem run_kind_tag (s : Machine) :
    (execute_ITYPE 1 (.Regidx 0) (.Regidx 17) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x17 1#64) := rfl

theorem run_limit (s : Machine) :
    (execute_ITYPE 8 (.Regidx 0) (.Regidx 17) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x17 8#64) := rfl

theorem run_clear_value (s : Machine) :
    (execute_ITYPE 0 (.Regidx 0) (.Regidx 10) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x10 0#64) := rfl

theorem run_success (s : Machine) :
    (execute_ITYPE 1 (.Regidx 0) (.Regidx 11) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x11 1#64) := rfl

theorem run_upper (s : Machine) :
    (execute_UTYPE 2 (.Regidx 17) .LUI).run s =
      .ok (.Retire_Success ()) (put s .x17 8192#64) := rfl

theorem run_lower (s : Machine) (a : Address) (ha : s.regs.get? .x17 = some a) :
    (execute_ITYPE 1216 (.Regidx 17) (.Regidx 17) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x17 (a + 1216#64)) := by
  have reada : (rX_bits (.Regidx 17)).run s = .ok a s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x17 a ha]
  simp only [execute_ITYPE, run_bind, reada, run_pure]
  rfl

theorem run_increment (s : Machine) (a : Address) (ha : s.regs.get? .x28 = some a) :
    (execute_ITYPE 1 (.Regidx 28) (.Regidx 28) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x28 (a + 1#64)) := by
  have reada : (rX_bits (.Regidx 28)).run s = .ok a s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x28 a ha]
  simp only [execute_ITYPE, run_bind, reada, run_pure]
  rfl

theorem run_decrement (s : Machine) (a : Address) (ha : s.regs.get? .x6 = some a) :
    (execute_ITYPE (-1) (.Regidx 6) (.Regidx 6) .ADDI).run s =
      .ok (.Retire_Success ()) (put s .x6 (a - 1#64)) := by
  have reada : (rX_bits (.Regidx 6)).run s = .ok a s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x6 a ha]
  simp only [execute_ITYPE, run_bind, reada, run_pure]
  rw [BitVec.sub_eq_add_neg]
  rfl

theorem run_take_item (s : Machine) (b : Address)
    (hb : s.regs.get? .x11 = some b) :
    (execute_RTYPE (.Regidx 11) (.Regidx 0) (.Regidx 12) .ADD).run s =
      .ok (.Retire_Success ()) (put s .x12 (b)) := by
  have readZero : (rX_bits (.Regidx 0)).run s = .ok (0#64) s := rfl
  have readItem : (rX_bits (.Regidx 11)).run s = .ok b s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x11 b hb]
  simp only [execute_RTYPE, run_bind, readZero, readItem, run_pure, BitVec.zero_add]
  rfl

theorem run_scratch_add (s : Machine) (a b : Address)
    (ha : s.regs.get? .x10 = some a) (hb : s.regs.get? .x17 = some b) :
    (execute_RTYPE (.Regidx 17) (.Regidx 10) (.Regidx 28) .ADD).run s =
      .ok (.Retire_Success ()) (put s .x28 (a + b)) := by
  have reada : (rX_bits (.Regidx 10)).run s = .ok a s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x10 a ha]
  have readb : (rX_bits (.Regidx 17)).run s = .ok b s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x17 b hb]
  simp only [execute_RTYPE, run_bind, reada, readb, run_pure]
  rfl

theorem run_payload_add (s : Machine) (a b : Address)
    (ha : s.regs.get? .x28 = some a) (hb : s.regs.get? .x7 = some b) :
    (execute_RTYPE (.Regidx 7) (.Regidx 28) (.Regidx 28) .ADD).run s =
      .ok (.Retire_Success ()) (put s .x28 (a + b)) := by
  have reada : (rX_bits (.Regidx 28)).run s = .ok a s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x28 a ha]
  have readb : (rX_bits (.Regidx 7)).run s = .ok b s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x7 b hb]
  simp only [execute_RTYPE, run_bind, reada, readb, run_pure]
  rfl

theorem run_merge (s : Machine) (a b : Address)
    (ha : s.regs.get? .x10 = some a) (hb : s.regs.get? .x29 = some b) :
    (execute_RTYPE (.Regidx 29) (.Regidx 10) (.Regidx 10) .OR).run s =
      .ok (.Retire_Success ()) (put s .x10 (a ||| b)) := by
  have reada : (rX_bits (.Regidx 10)).run s = .ok a s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x10 a ha]
  have readb : (rX_bits (.Regidx 29)).run s = .ok b s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x29 b hb]
  simp only [execute_RTYPE, run_bind, reada, readb, run_pure]
  rfl

theorem run_shift (s : Machine) (a : Address) (ha : s.regs.get? .x10 = some a) :
    (execute_SHIFTIOP 8 (.Regidx 10) (.Regidx 10) .SLLI).run s =
      .ok (.Retire_Success ()) (put s .x10 (a <<< 8)) := by
  have reada : (rX_bits (.Regidx 10)).run s = .ok a s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x10 a ha]
  simp only [execute_SHIFTIOP, run_bind, reada, run_pure]
  rfl

theorem run_missing (s : Machine) (pc a : Address) (off : BitVec 13)
    (atPC : s.regs.get? .PC = some pc)
    (ha : s.regs.get? .x12 = some a)
    (aligned : Sail.BitVec.access (pc + sign_extend (m := 64) off) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE off (.Regidx 0#5) (.Regidx 12#5) .BEQ).run s =
      .ok (.Retire_Success ()) (if a = 0#64 then put s .nextPC (pc + sign_extend (m := 64) off) else s) := by
  let b : Address := 0
  have reada : (rX_bits (.Regidx 12#5)).run s = .ok a s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x12 a ha]
  have readb : (rX_bits (.Regidx 0#5)).run s = .ok b s := by
    rfl
  have branch := permit_jump s _ aligned compressed
  by_cases take : a = 0#64 <;>
    simp [execute_BTYPE, run_bind, run_pure, run_read s .PC pc atPC, reada, readb,
      RETIRE_SUCCESS, take, branch, b, zopz0zI_u, Sail.BitVec.toNatInt, BitVec.ult]

theorem run_kind_reject (s : Machine) (pc a b : Address) (off : BitVec 13)
    (atPC : s.regs.get? .PC = some pc)
    (ha : s.regs.get? .x5 = some a) (hb : s.regs.get? .x17 = some b)
    (aligned : Sail.BitVec.access (pc + sign_extend (m := 64) off) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE off (.Regidx 17#5) (.Regidx 5#5) .BNE).run s =
      .ok (.Retire_Success ()) (if a ≠ b then put s .nextPC (pc + sign_extend (m := 64) off) else s) := by
  have reada : (rX_bits (.Regidx 5#5)).run s = .ok a s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x5 a ha]
  have readb : (rX_bits (.Regidx 17#5)).run s = .ok b s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x17 b hb]
  have branch := permit_jump s _ aligned compressed
  by_cases take : a = b <;>
    simp [execute_BTYPE, run_bind, run_pure, run_read s .PC pc atPC, reada, readb,
      RETIRE_SUCCESS, take, branch, zopz0zI_u, Sail.BitVec.toNatInt, BitVec.ult]

theorem run_size_reject (s : Machine) (pc a b : Address) (off : BitVec 13)
    (atPC : s.regs.get? .PC = some pc)
    (ha : s.regs.get? .x17 = some a) (hb : s.regs.get? .x6 = some b)
    (aligned : Sail.BitVec.access (pc + sign_extend (m := 64) off) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE off (.Regidx 6#5) (.Regidx 17#5) .BLTU).run s =
      .ok (.Retire_Success ()) (if a.toNat < b.toNat then put s .nextPC (pc + sign_extend (m := 64) off) else s) := by
  have reada : (rX_bits (.Regidx 17#5)).run s = .ok a s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x17 a ha]
  have readb : (rX_bits (.Regidx 6#5)).run s = .ok b s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x6 b hb]
  have branch := permit_jump s _ aligned compressed
  by_cases take : a.toNat < b.toNat <;>
    simp [execute_BTYPE, run_bind, run_pure, run_read s .PC pc atPC, reada, readb,
      RETIRE_SUCCESS, take, branch, zopz0zI_u, Sail.BitVec.toNatInt, BitVec.ult]

theorem run_empty (s : Machine) (pc a : Address) (off : BitVec 13)
    (atPC : s.regs.get? .PC = some pc)
    (ha : s.regs.get? .x6 = some a)
    (aligned : Sail.BitVec.access (pc + sign_extend (m := 64) off) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE off (.Regidx 0#5) (.Regidx 6#5) .BEQ).run s =
      .ok (.Retire_Success ()) (if a = 0#64 then put s .nextPC (pc + sign_extend (m := 64) off) else s) := by
  let b : Address := 0
  have reada : (rX_bits (.Regidx 6#5)).run s = .ok a s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x6 a ha]
  have readb : (rX_bits (.Regidx 0#5)).run s = .ok b s := by
    rfl
  have branch := permit_jump s _ aligned compressed
  by_cases take : a = 0#64 <;>
    simp [execute_BTYPE, run_bind, run_pure, run_read s .PC pc atPC, reada, readb,
      RETIRE_SUCCESS, take, branch, b, zopz0zI_u, Sail.BitVec.toNatInt, BitVec.ult]

theorem run_zero_byte (s : Machine) (pc a : Address) (off : BitVec 13)
    (atPC : s.regs.get? .PC = some pc)
    (ha : s.regs.get? .x29 = some a)
    (aligned : Sail.BitVec.access (pc + sign_extend (m := 64) off) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE off (.Regidx 0#5) (.Regidx 29#5) .BEQ).run s =
      .ok (.Retire_Success ()) (if a = 0#64 then put s .nextPC (pc + sign_extend (m := 64) off) else s) := by
  let b : Address := 0
  have reada : (rX_bits (.Regidx 29#5)).run s = .ok a s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x29 a ha]
  have readb : (rX_bits (.Regidx 0#5)).run s = .ok b s := by
    rfl
  have branch := permit_jump s _ aligned compressed
  by_cases take : a = 0#64 <;>
    simp [execute_BTYPE, run_bind, run_pure, run_read s .PC pc atPC, reada, readb,
      RETIRE_SUCCESS, take, branch, b, zopz0zI_u, Sail.BitVec.toNatInt, BitVec.ult]

theorem run_repeat (s : Machine) (pc a : Address) (off : BitVec 13)
    (atPC : s.regs.get? .PC = some pc)
    (ha : s.regs.get? .x6 = some a)
    (aligned : Sail.BitVec.access (pc + sign_extend (m := 64) off) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE off (.Regidx 0#5) (.Regidx 6#5) .BNE).run s =
      .ok (.Retire_Success ()) (if a ≠ 0#64 then put s .nextPC (pc + sign_extend (m := 64) off) else s) := by
  let b : Address := 0
  have reada : (rX_bits (.Regidx 6#5)).run s = .ok a s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x6 a ha]
  have readb : (rX_bits (.Regidx 0#5)).run s = .ok b s := by
    rfl
  have branch := permit_jump s _ aligned compressed
  by_cases take : a = 0#64 <;>
    simp [execute_BTYPE, run_bind, run_pure, run_read s .PC pc atPC, reada, readb,
      RETIRE_SUCCESS, take, branch, b, zopz0zI_u, Sail.BitVec.toNatInt, BitVec.ult]

theorem run_load_kind {mapping : LinuxMapping} {s : Machine} {addr address status : Address}
    (mode : SATPMode) (known : s.regs.get? .x12 = some addr)
    (effective : addr + 0#64 = address) (aligned : address.toNat % 8 = 0)
    (unmasked : (transform_effective_address (.Virtaddr address) (.Load .Data)).run s =
      .ok (.Virtaddr address) s)
    (atStatus : s.regs.get? .mstatus = some status) (mp : _get_Mstatus_MPRV status = 0#1)
    (user : s.regs.get? .cur_privilege = some .User)
    (satp : (LeanRV64D.Functions.translationMode .User).run s = .ok mode s)
    (loan : OrdinaryRead mapping s address 8 (.Load .Data)) :
    (execute_LOAD 0 (.Regidx 12) (.Regidx 5) false 8).run s =
      .ok (.Retire_Success ()) (put s .x5 (mappedBytes mapping address 8)) := by
  have read : (rX_bits (.Regidx 12)).run s = .ok addr s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x12 addr known]
  have source : (get_transformed_data_addr (.Regidx 12) 0#64 (.Load .Data) 8).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr address)) s := by
    simp only [get_transformed_data_addr, ext_data_get_addr, run_bind, run_pure, read,
      effective, unmasked]
  have source' : (get_transformed_data_addr (.Regidx 12#5) _ (.Load .Data) 8).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr address)) s := source
  have mappedRead := word_vmem_from_RAM status mode atStatus mp user satp aligned loan
  have vm : (vmem_read (.Regidx 12) 0#64 8 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes mapping address 8)) s := by
    simp only [EStateM.run] at source' mappedRead
    simp [vmem_read, SailME.run, PreSail.PreSailME.run, ExceptT.run, ExceptT.mk,
      ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
      MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
      pure, EStateM.pure, source', mappedRead]
  have sign : sign_extend (m := 64) (0 : BitVec 12) = 0#64 := rfl
  have assertion : ((LeanRV64D.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, assertion, sign, vm]
  have extend : extend_value false (mappedBytes mapping address 8) = mappedBytes mapping address 8 := by
    change (mappedBytes mapping address 8).signExtend 64 = _
    exact BitVec.signExtend_eq _
  rw [extend]
  rfl

theorem run_load_length {mapping : LinuxMapping} {s : Machine} {addr address status : Address}
    (mode : SATPMode) (known : s.regs.get? .x12 = some addr)
    (effective : addr + 16#64 = address) (aligned : address.toNat % 8 = 0)
    (unmasked : (transform_effective_address (.Virtaddr address) (.Load .Data)).run s =
      .ok (.Virtaddr address) s)
    (atStatus : s.regs.get? .mstatus = some status) (mp : _get_Mstatus_MPRV status = 0#1)
    (user : s.regs.get? .cur_privilege = some .User)
    (satp : (LeanRV64D.Functions.translationMode .User).run s = .ok mode s)
    (loan : OrdinaryRead mapping s address 8 (.Load .Data)) :
    (execute_LOAD 16 (.Regidx 12) (.Regidx 6) false 8).run s =
      .ok (.Retire_Success ()) (put s .x6 (mappedBytes mapping address 8)) := by
  have read : (rX_bits (.Regidx 12)).run s = .ok addr s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x12 addr known]
  have source : (get_transformed_data_addr (.Regidx 12) 16#64 (.Load .Data) 8).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr address)) s := by
    simp only [get_transformed_data_addr, ext_data_get_addr, run_bind, run_pure, read,
      effective, unmasked]
  have source' : (get_transformed_data_addr (.Regidx 12#5) _ (.Load .Data) 8).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr address)) s := source
  have mappedRead := word_vmem_from_RAM status mode atStatus mp user satp aligned loan
  have vm : (vmem_read (.Regidx 12) 16#64 8 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes mapping address 8)) s := by
    simp only [EStateM.run] at source' mappedRead
    simp [vmem_read, SailME.run, PreSail.PreSailME.run, ExceptT.run, ExceptT.mk,
      ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
      MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
      pure, EStateM.pure, source', mappedRead]
  have sign : sign_extend (m := 64) (16 : BitVec 12) = 16#64 := rfl
  have assertion : ((LeanRV64D.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, assertion, sign, vm]
  have extend : extend_value false (mappedBytes mapping address 8) = mappedBytes mapping address 8 := by
    change (mappedBytes mapping address 8).signExtend 64 = _
    exact BitVec.signExtend_eq _
  rw [extend]
  rfl

theorem run_load_offset {mapping : LinuxMapping} {s : Machine} {addr address status : Address}
    (mode : SATPMode) (known : s.regs.get? .x12 = some addr)
    (effective : addr + 8#64 = address) (aligned : address.toNat % 8 = 0)
    (unmasked : (transform_effective_address (.Virtaddr address) (.Load .Data)).run s =
      .ok (.Virtaddr address) s)
    (atStatus : s.regs.get? .mstatus = some status) (mp : _get_Mstatus_MPRV status = 0#1)
    (user : s.regs.get? .cur_privilege = some .User)
    (satp : (LeanRV64D.Functions.translationMode .User).run s = .ok mode s)
    (loan : OrdinaryRead mapping s address 8 (.Load .Data)) :
    (execute_LOAD 8 (.Regidx 12) (.Regidx 7) false 8).run s =
      .ok (.Retire_Success ()) (put s .x7 (mappedBytes mapping address 8)) := by
  have read : (rX_bits (.Regidx 12)).run s = .ok addr s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x12 addr known]
  have source : (get_transformed_data_addr (.Regidx 12) 8#64 (.Load .Data) 8).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr address)) s := by
    simp only [get_transformed_data_addr, ext_data_get_addr, run_bind, run_pure, read,
      effective, unmasked]
  have source' : (get_transformed_data_addr (.Regidx 12#5) _ (.Load .Data) 8).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr address)) s := source
  have mappedRead := word_vmem_from_RAM status mode atStatus mp user satp aligned loan
  have vm : (vmem_read (.Regidx 12) 8#64 8 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes mapping address 8)) s := by
    simp only [EStateM.run] at source' mappedRead
    simp [vmem_read, SailME.run, PreSail.PreSailME.run, ExceptT.run, ExceptT.mk,
      ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
      MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
      pure, EStateM.pure, source', mappedRead]
  have sign : sign_extend (m := 64) (8 : BitVec 12) = 8#64 := rfl
  have assertion : ((LeanRV64D.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, assertion, sign, vm]
  have extend : extend_value false (mappedBytes mapping address 8) = mappedBytes mapping address 8 := by
    change (mappedBytes mapping address 8).signExtend 64 = _
    exact BitVec.signExtend_eq _
  rw [extend]
  rfl

theorem run_load_byte {mapping : LinuxMapping} {s : Machine} {addr address status : Address}
    (mode : SATPMode) (known : s.regs.get? .x28 = some addr)
    (effective : addr + 0#64 = address)
    (unmasked : (transform_effective_address (.Virtaddr address) (.Load .Data)).run s =
      .ok (.Virtaddr address) s)
    (atStatus : s.regs.get? .mstatus = some status) (mp : _get_Mstatus_MPRV status = 0#1)
    (user : s.regs.get? .cur_privilege = some .User)
    (satp : (LeanRV64D.Functions.translationMode .User).run s = .ok mode s)
    (loan : OrdinaryRead mapping s address 1 (.Load .Data)) :
    (execute_LOAD 0 (.Regidx 28) (.Regidx 29) true 1).run s =
      .ok (.Retire_Success ()) (put s .x29 ((mapping.byteAt address).zeroExtend 64)) := by
  have read : (rX_bits (.Regidx 28)).run s = .ok addr s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x28 addr known]
  have source : (get_transformed_data_addr (.Regidx 28) 0#64 (.Load .Data) 1).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr address)) s := by
    simp only [get_transformed_data_addr, ext_data_get_addr, run_bind, run_pure, read,
      effective, unmasked]
  have source' : (get_transformed_data_addr (.Regidx 28#5) _ (.Load .Data) 1).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr address)) s := source
  have mappedRead := byte_vmem_from_RAM status mode atStatus mp user satp loan
  have vm : (vmem_read (.Regidx 28) 0#64 1 (.Load .Data) false false false).run s =
      .ok (.Ok (mapping.byteAt address)) s := by
    simp only [EStateM.run] at source' mappedRead
    simp [vmem_read, SailME.run, PreSail.PreSailME.run, ExceptT.run, ExceptT.mk,
      ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
      MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
      pure, EStateM.pure, source', mappedRead]
  have sign : sign_extend (m := 64) (0 : BitVec 12) = 0#64 := rfl
  have assertion : ((LeanRV64D.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, assertion, sign, vm]
  rfl

end Discv5.ItemUInt.RISCV64
