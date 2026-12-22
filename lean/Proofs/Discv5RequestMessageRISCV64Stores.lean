import Proofs.Discv5RequestMessageRISCV64Scalar
import Proofs.Discv5StoreBERISCV64RAM

namespace Discv5.RequestMessage.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement OrdinaryWordWrite patchWord patch_word_frame patch_word_outside
  virtualWordWrite word_regs)
open Discv5.StoreBE.RISCV64 (OrdinaryByteWrite patchRAM patchRAM_outside virtualByteWrite)

theorem run_byte_store {s : Machine} {address physical data : Address}
    (ram : OrdinaryByteWrite s address physical) (src dst : Gpr)
    (pointer : dst.read s = some address) (source : src.read s = some data) :
    (execute_STORE 0 (.Regidx src.number) (.Regidx dst.number) 1).run s =
      .ok (.Retire_Success ()) (patchRAM s physical (data.truncate 8)) := by
  have read := src.run_read s data source
  have writes : (vmem_write (.Regidx dst.number) 0#64 1 (data.truncate 8) (.Store .Data)
      false false false).run s = .ok (.Ok true) (patchRAM s physical (data.truncate 8)) := by
    have pointerRead := dst.run_read s address pointer
    have unmasked := ram.unmasked
    have write := virtualByteWrite ram (data.truncate 8)
    simp only [EStateM.run] at pointerRead unmasked write
    simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, pointerRead, unmasked, write,
      SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
      ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
      Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure, BitVec.add_zero]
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

theorem Frame.patchByte {p : Placement} {s t : Machine} {base addr : Address} (data : BitVec 8)
    (entry : Entry p s base) (frame : Frame p s t) (span : (temporary s).Contains addr) :
    Frame p s (patchRAM t (p.physical addr) data) := by
  have ram : RAMFrame p.ordinary t (patchRAM t (p.physical addr) data) := by
    exact RAMFrame.insert (entry.platform.ownedOrdinary _ ⟨temporary s, by simp [owned], span⟩) data
  have unchanged : Kept t (patchRAM t (p.physical addr) data) := ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨⟨frame.stable.1.trans unchanged, frame.stable.2.trans ram⟩, ?_, frame.present, frame.slots⟩
  intro phys outside
  have ne : phys ≠ p.physical addr := fun h => outside ⟨addr, ⟨temporary s, by simp [owned], span⟩, h⟩
  have atNat : phys.toNat ≠ (p.physical addr).toNat := fun h => ne (BitVec.eq_of_toNat_eq h)
  exact (patchRAM_outside _ _ _ _ atNat).trans (frame.outside phys outside)

def byteAdvance (p : Placement) (base : Address) (i : Fin 71) (s : Machine)
    (addr word next : Address) : Machine :=
  put (patchRAM (prepared base i s) (p.physical addr) (word.truncate 8)) .PC next

theorem Cursor.storeTemp {p : Placement} {initial s : Machine} {base : Address} {i j : Fin 71}
    (entry : Entry p initial base) (c : Cursor p initial base i s) (word addr : Address)
    (dst : Gpr) (known : Gpr.read (prepared base i s) .x5 = some word)
    (pointer : Gpr.read (prepared base i s) dst = some addr)
    (span : (temporary initial).Contains addr)
    (opcode : (siteAt i).scalar = .STORE (0, .Regidx 5, .Regidx dst.number, 1))
    (observation : observed s (sitePC base i) (siteAt i) = event base i addr)
    (next : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    let t := byteAdvance p base i s addr word (sitePC base j)
    CallerReplay base (link initial) s [event base i addr] t ∧ Cursor p initial base j t := by
  have prepFrame := c.frame.put .nextPC (sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width) (by decide)
  have ram := entry.platform.byteWriteRam _ prepFrame.stable addr (.inl span)
  have effect : (executeScalar (siteAt i).scalar).run (prepared base i s) =
      .ok (.Retire_Success ()) (patchRAM (prepared base i s) (p.physical addr) (word.truncate 8)) := by
    rw [opcode]
    exact run_byte_store ram .x5 dst pointer known
  have following : sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width = sitePC base j := by
    unfold sitePC
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, next]
  have npc : (patchRAM (prepared base i s) (p.physical addr) (word.truncate 8)).regs.get? .nextPC =
      some (sitePC base j) :=
    (read_put _ _ _).trans (congrArg some following)
  have run := retire_at entry c.frame (site_mem i) c.pc effect npc
  unfold sitePC at observation
  rw [observation] at run
  refine ⟨run, ⟨(prepFrame.patchByte (word.truncate 8) entry span).put .PC _ (by decide), read_put _ _ _, ?_, ?_⟩⟩
  · change (put (prepared base i s) .PC (sitePC base j)).regs.get? .x2 = _
    rw [read_put_other _ _ _ _ (by decide)]
    exact (read_put_other _ _ _ _ (by decide)).trans c.stack
  · intro address owns
    have apart : (p.physical address).toNat ≠ (p.physical addr).toNat := by
      intro eq
      have virtual := entry.platform.ownedDistinct address addr ⟨Discv5.RequestMessage.RISCV64.stack initial, by simp [owned], owns⟩
        ⟨temporary initial, by simp [owned], span⟩ (BitVec.eq_of_toNat_eq eq)
      have split : (Discv5.RequestMessage.RISCV64.stack initial).Disjoint (temporary initial) :=
        (List.pairwise_cons.mp entry.ownedApart).1 _ (by simp)
      exact split address owns (virtual ▸ span)
    exact (patchRAM_outside _ _ _ _ apart).trans (c.memory address owns)

end Discv5.RequestMessage.RISCV64
