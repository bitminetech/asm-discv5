import Proofs.Discv5MsgFinishRISCV64Scalar
import Proofs.Discv5StoreBERISCV64RAM

namespace Discv5.MsgFinish.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement OrdinaryWordWrite patchWord patch_word_frame patch_word_outside
  virtualWordWrite word_regs)
open Discv5.StoreBE.RISCV64 (OrdinaryByteWrite patchRAM patchRAM_outside registerByteWrite)

theorem outputWordWrite {s : Machine} {address base offset physical : Address}
    (ram : OrdinaryWordWrite s address physical) (aligned : address.toNat % 8 = 0)
    (pointer : s.regs.get? .x19 = some base) (addressAt : base + offset = address) (word : Address) :
    (vmem_write (.Regidx 19) offset 8 word (.Store .Data) false false false).run s =
      .ok (.Ok true) (patchWord s physical word) := by
  have read : (rX_bits (.Regidx 19#5)).run s = .ok base s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x19 base pointer]
  have unmasked := ram.unmasked
  have writes := virtualWordWrite ram aligned word
  simp only [EStateM.run] at read unmasked writes
  simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, read, unmasked, writes, addressAt,
    SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
    ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]

theorem run_output_word {s : Machine} {address base physical word : Address} (reg : regidx)
    (imm : BitVec 12) (ram : OrdinaryWordWrite s address physical) (aligned : address.toNat % 8 = 0)
    (pointer : s.regs.get? .x19 = some base) (addressAt : base + sign_extend (m := 64) imm = address)
    (source : (rX_bits reg).run s = .ok word s) :
    (execute_STORE imm reg (.Regidx 19) 8).run s = .ok (.Retire_Success ()) (patchWord s physical word) := by
  have writes := outputWordWrite ram aligned pointer addressAt word
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb word ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 8) = word := by
    change (word.extractLsb' 0 64).setWidth 64 = word
    rw [BitVec.setWidth_eq, BitVec.extractLsb'_eq_self]
  simp only [execute_STORE, run_bind, run_pure, width, source]
  erw [low, writes]
  rfl

theorem run_output_byte {s : Machine} {address physical data : Address}
    (ram : OrdinaryByteWrite s address physical) (pointer : s.regs.get? .x10 = some address)
    (source : s.regs.get? .x9 = some data) :
    (execute_STORE 0 (.Regidx 9) (.Regidx 10) 1).run s =
      .ok (.Retire_Success ()) (patchRAM s physical (data.truncate 8)) := by
  have read : (rX_bits (.Regidx 9)).run s = .ok data s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x9 data source]
  have writes := registerByteWrite ram pointer (data.truncate 8)
  have assertWidth : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb data ((Int.ofNat (1 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 1) =
      data.truncate 8 := by
    change (data.extractLsb' 0 8).setWidth 8 = data.setWidth 8
    rw [BitVec.setWidth_eq, ← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
  have imm : sign_extend (m := 64) (0 : BitVec 12) = 0#64 := rfl
  simp only [execute_STORE, run_bind, run_pure, assertWidth, read, imm]
  erw [low, writes]
  rfl

theorem Frame.patchOutput {p : Placement} {s t : Machine} {base addr data : Address}
    (entry : Entry p s base) (frame : Frame p s t) (span : Span (output s) addr 8)
    (aligned : addr.toNat % 8 = 0) : Frame p s (patchWord t (p.physical addr) data) := by
  have back (i : Nat) (hi : i < 8) := entry.platform.outputContiguous addr span aligned i hi
  have ram := patch_word_frame (s := t) (physical := p.physical addr) (value := data) (fun i hi => by
    rw [← back i hi]
    exact entry.platform.outputOrdinary _ (span i hi))
  have kept (indices : List Nat) (start : Machine) : Kept start (indices.foldl
      (fun m i => patchRAM m (p.physical addr + BitVec.ofNat 64 i) ((data >>> (8 * i)).setWidth 8)) start) := by
    induction indices generalizing start with
    | nil => exact .refl _
    | cons i tail ih =>
      have one : Kept start (patchRAM start (p.physical addr + BitVec.ofNat 64 i)
          ((data >>> (8 * i)).setWidth 8)) := ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
      exact one.trans (ih _)
  refine ⟨⟨frame.stable.1.trans (kept _ _), frame.stable.2.trans ram⟩, ?_, frame.slots⟩
  intro phys outside
  have same := patch_word_outside (s := t) (physical := p.physical addr) (value := data) (addr := phys)
    (fun i hi equal => outside ⟨addr + BitVec.ofNat 64 i, Or.inr (span i hi), equal.trans (back i hi).symm⟩)
  exact same.trans (frame.outside _ outside)

theorem Frame.patchByte {p : Placement} {s t : Machine} {base addr : Address} (data : BitVec 8)
    (entry : Entry p s base) (frame : Frame p s t) (span : (output s).Contains addr) :
    Frame p s (patchRAM t (p.physical addr) data) := by
  have ram : RAMFrame p.ordinary t (patchRAM t (p.physical addr) data) := by
    exact RAMFrame.insert (entry.platform.outputOrdinary _ span) data
  have unchanged : Kept t (patchRAM t (p.physical addr) data) := ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨⟨frame.stable.1.trans unchanged, frame.stable.2.trans ram⟩, ?_, frame.slots⟩
  intro phys outside
  have ne : phys ≠ p.physical addr := fun h => outside ⟨addr, .inr span, h⟩
  have atNat : phys.toNat ≠ (p.physical addr).toNat := fun h => ne (BitVec.eq_of_toNat_eq h)
  exact (patchRAM_outside _ _ _ _ atNat).trans (frame.outside phys outside)

private theorem patch_output_preserves_stack {p : Placement} {initial s : Machine} {base addr word : Address}
    (entry : Entry p initial base) (old : StackCells p initial s)
    (span : Span (output initial) addr 8) (aligned : addr.toNat % 8 = 0) :
    StackCells p initial (patchWord s (p.physical addr) word) := by
  intro stackAddr stackMem
  have unchanged := patch_word_outside (s := s) (physical := p.physical addr) (value := word)
    (addr := p.physical stackAddr) (fun j hj same => entry.platform.disjoint
      (addr + BitVec.ofNat 64 j) stackAddr (.inr (.inr (span j hj))) stackMem
      ((entry.platform.outputContiguous _ span aligned j hj).trans same.symm))
  exact unchanged.trans (old _ stackMem)

def wordAdvance (p : Placement) (base : Address) (i : Fin 57) (s : Machine)
    (addr word next : Address) : Machine :=
  put (patchWord (prepared base i s) (p.physical addr) word) .PC next

theorem Cursor.storeWord {p : Placement} {initial s : Machine} {base : Address} {i j : Fin 57}
    (entry : Entry p initial base) (c : Cursor p initial base i s)
    (src : Gpr) (word addr ptr : Address) (imm : BitVec 12)
    (known : src.read (prepared base i s) = some word)
    (pointer : s.regs.get? .x19 = some ptr)
    (atAddr : ptr + imm.signExtend 64 = addr)
    (span : Span (output initial) addr 8) (aligned : addr.toNat % 8 = 0)
    (opcode : (siteAt i).scalar = .STORE (imm, .Regidx src.number, .Regidx 19, 8))
    (next : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    let t := wordAdvance p base i s addr word (sitePC base j)
    BodyReplay base (link initial) s [event base i addr] t ∧ Cursor p initial base j t := by
  have prepFrame := c.frame.put .nextPC (sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width) (by decide)
  have ram := entry.platform.outputWordRam _ prepFrame.stable addr span aligned
  have ptrReady : (prepared base i s).regs.get? .x19 = some ptr :=
    (read_put_other _ _ _ _ (by decide)).trans pointer
  have effect : (executeScalar (siteAt i).scalar).run (prepared base i s) =
      .ok (.Retire_Success ()) (patchWord (prepared base i s) (p.physical addr) word) := by
    rw [opcode]
    exact run_output_word _ _ ram aligned ptrReady atAddr (src.run_read _ _ known)
  have following : sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width = sitePC base j := by
    unfold sitePC
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, next]
  have npc : (patchWord (prepared base i s) (p.physical addr) word).regs.get? .nextPC = some (sitePC base j) := by
    rw [word_regs]
    exact (read_put _ _ _).trans (congrArg some following)
  have observation : observed s (sitePC base i) (siteAt i) = event base i addr := by
    unfold observed event effectiveAddress
    rw [opcode]
    change observe _ _ ((s.regs.get? .x19).getD 0 + imm.signExtend 64) = _
    rw [pointer]
    exact congrArg (observe _ _) atAddr
  have run := retire_at entry c.frame (site_mem i) c.pc effect npc
  unfold sitePC at observation
  rw [observation] at run
  refine ⟨run, ⟨(prepFrame.patchOutput entry span aligned).put .PC _ (by decide), read_put _ _ _, ?_, ?_⟩⟩
  · simp only [wordAdvance, prepared]
    rw [read_put_other _ _ _ _ (by decide), word_regs, read_put_other _ _ _ _ (by decide)]
    exact c.stack
  · exact patch_output_preserves_stack entry c.memory span aligned

def byteAdvance (p : Placement) (base : Address) (i : Fin 57) (s : Machine)
    (addr word next : Address) : Machine :=
  put (patchRAM (prepared base i s) (p.physical addr) (word.truncate 8)) .PC next

theorem Cursor.storeKind {p : Placement} {initial s : Machine} {base : Address} {i j : Fin 57}
    (entry : Entry p initial base) (c : Cursor p initial base i s) (word addr : Address)
    (known : s.regs.get? .x9 = some word) (pointer : s.regs.get? .x10 = some addr)
    (span : (output initial).Contains addr)
    (opcode : (siteAt i).scalar = .STORE (0, .Regidx 9, .Regidx 10, 1))
    (next : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    let t := byteAdvance p base i s addr word (sitePC base j)
    BodyReplay base (link initial) s [event base i addr] t ∧ Cursor p initial base j t := by
  have prepFrame := c.frame.put .nextPC (sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width) (by decide)
  have ram := entry.platform.outputRam _ prepFrame.stable addr span
  have ptrReady : (prepared base i s).regs.get? .x10 = some addr :=
    (read_put_other _ _ _ _ (by decide)).trans pointer
  have srcReady : (prepared base i s).regs.get? .x9 = some word :=
    (read_put_other _ _ _ _ (by decide)).trans known
  have effect : (executeScalar (siteAt i).scalar).run (prepared base i s) =
      .ok (.Retire_Success ()) (patchRAM (prepared base i s) (p.physical addr) (word.truncate 8)) := by
    rw [opcode]
    exact run_output_byte ram ptrReady srcReady
  have following : sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width = sitePC base j := by
    unfold sitePC
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, next]
  have npc : (patchRAM (prepared base i s) (p.physical addr) (word.truncate 8)).regs.get? .nextPC =
      some (sitePC base j) :=
    (read_put _ _ _).trans (congrArg some following)
  have observation : observed s (sitePC base i) (siteAt i) = event base i addr := by
    unfold observed event effectiveAddress
    rw [opcode]
    change observe _ _ ((s.regs.get? .x10).getD 0 + 0#64) = _
    rw [pointer]
    simp only [Option.getD_some, BitVec.add_zero]
  have run := retire_at entry c.frame (site_mem i) c.pc effect npc
  unfold sitePC at observation
  rw [observation] at run
  refine ⟨run, ⟨(prepFrame.patchByte (word.truncate 8) entry span).put .PC _ (by decide), read_put _ _ _, ?_, ?_⟩⟩
  · change (put (prepared base i s) .PC (sitePC base j)).regs.get? .x2 = _
    rw [read_put_other _ _ _ _ (by decide)]
    exact (read_put_other _ _ _ _ (by decide)).trans c.stack
  · intro address inside
    have apart := entry.platform.disjoint addr address (.inr (.inr span)) inside
    have diff : (p.physical address).toNat ≠ (p.physical addr).toNat :=
      fun h => apart (BitVec.eq_of_toNat_eq h).symm
    exact (patchRAM_outside _ _ _ _ diff).trans (c.memory address inside)

end Discv5.MsgFinish.RISCV64
