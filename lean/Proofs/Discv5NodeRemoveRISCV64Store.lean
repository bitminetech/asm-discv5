import Reference.Discv5NodeRemove
import Proofs.Discv5NodeRemoveRISCV64Replay
import Proofs.Discv5StoreBERISCV64RAM
import Proofs.Discv5ENREndpointRISCV64RAM
import Proofs.Discv5ENREndpointRISCV64Memory

namespace Discv5.Model.NodeRemove.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.StoreBE.RISCV64 (OrdinaryByteWrite patchRAM virtualByteWrite)
open Discv5.ENREndpoint.RISCV64 (OrdinaryWrite writeRAM virtualWrite8)
open Discv5.Reference.NodeRemove (Store)

theorem write_byte_from_register {s : Machine} {virtual physical : Address}
    (ram : OrdinaryByteWrite s virtual physical) (reg : regidx) (origin offset : Address)
    (known : (rX_bits reg).run s = .ok origin s) (address : origin + offset = virtual)
    (byte : BitVec 8) :
    (vmem_write reg offset 1 byte (.Store .Data) false false false).run s =
      .ok (.Ok true) (patchRAM s physical byte) := by
  have source : (get_transformed_data_addr reg offset (.Store .Data) 1).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr virtual)) s := by
    simp only [get_transformed_data_addr, ext_data_get_addr, run_bind, run_pure,
      known, address, ram.unmasked]
  have writes := virtualByteWrite ram byte
  simp only [EStateM.run] at source writes
  simp [vmem_write, SailME.run, PreSail.PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, source, writes]

theorem write_word_from_register {s : Machine} {virtual physical : Address}
    (ram : OrdinaryWrite s virtual physical 8) (reg : regidx) (origin offset : Address)
    (known : (rX_bits reg).run s = .ok origin s) (address : origin + offset = virtual)
    (aligned : virtual.toNat % 8 = 0) (value : Address) :
    (vmem_write reg offset 8 value (.Store .Data) false false false).run s =
      .ok (.Ok true) (writeRAM s physical 8 value) := by
  have source : (get_transformed_data_addr reg offset (.Store .Data) 8).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr virtual)) s := by
    simp only [get_transformed_data_addr, ext_data_get_addr, run_bind, run_pure, known,
      address, ram.unmasked]
  have writes := virtualWrite8 ram aligned value
  simp only [EStateM.run] at source writes
  simp [vmem_write, SailME.run, PreSail.PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, source, writes]

theorem run_storeByte {s : Machine} (source dest : regidx) (imm : BitVec 12) (value : Address)
    (reads : (rX_bits source).run s = .ok value s) {physical : Address}
    (writes : (vmem_write dest (imm.signExtend 64) 1 (value.setWidth 8) (.Store .Data) false false false).run s =
      .ok (.Ok true) (patchRAM s physical (value.setWidth 8))) :
    (execute_STORE imm source dest 1).run s =
      .ok (.Retire_Success ()) (patchRAM s physical (value.setWidth 8)) := by
  have assertion : ((PreSail.assert (1 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb value ((Int.ofNat (1 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 1) =
      value.setWidth 8 := by
    change (value.extractLsb' 0 8).setWidth 8 = value.setWidth 8
    rw [BitVec.setWidth_eq, ← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
  simp only [execute_STORE, run_bind, run_pure, assertion, reads,
    show sign_extend (m := 64) imm = imm.signExtend 64 from rfl]
  erw [low, writes]
  rfl

theorem run_storeWord {s : Machine} (source dest : regidx) (imm : BitVec 12) (value : Address)
    (reads : (rX_bits source).run s = .ok value s) {physical : Address}
    (writes : (vmem_write dest (imm.signExtend 64) 8 value (.Store .Data) false false false).run s =
      .ok (.Ok true) (writeRAM s physical 8 value)) :
    (execute_STORE imm source dest 8).run s =
      .ok (.Retire_Success ()) (writeRAM s physical 8 value) := by
  have assertion : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb value ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 8) = value := by
    change (value.extractLsb' 0 64).setWidth 64 = value
    rw [BitVec.setWidth_eq, ← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
    rfl
  simp only [execute_STORE, run_bind, run_pure, assertion, reads,
    show sign_extend (m := 64) imm = imm.signExtend 64 from rfl]
  erw [low, writes]
  rfl

theorem patch_kept (s : Machine) (a : Address) (value : BitVec 8) :
    Preserves s (patchRAM s a value) :=
  ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩

theorem word_kept (s : Machine) (a : Address) (value : Address) :
    Preserves s (writeRAM s a 8 value) :=
  ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩

theorem patch_stable {place : Placement} {table : Region} {initial s : Machine}
    (kept : Stable place table initial s) {address : Address} (inside : table.Contains address)
    (value : BitVec 8) : Stable place table initial (patchRAM s (place.backing address) value) :=
  ⟨kept.1.trans (patch_kept s _ value),
    kept.2.trans (RAMFrame.insert ⟨address, inside, rfl⟩ value)⟩

theorem storeFrame {place : Placement} {table : Region} {s : Machine} {physical : Address}
    {width : Nat} {value : BitVec (8 * width)}
    (cover : ∀ i < width, owned place table (physical + BitVec.ofNat 64 i)) :
    RAMFrame (owned place table) s (writeRAM s physical width value) := by
  refine ⟨?_,Discv5.ENREndpoint.RISCV64.writeRAM_present s physical width value⟩
  intro p outside
  unfold writeRAM
  dsimp only
  have preserves (initial : Std.ExtHashMap Nat (BitVec 8)) (indices : List Nat)
      (good : ∀ i ∈ indices, i < width) :
      (indices.foldl (fun mem i =>
        mem.insert (physical + BitVec.ofNat 64 i).toNat ((value >>> (8 * i)).setWidth 8))
          initial)[p.toNat]? = initial[p.toNat]? := by
    induction indices generalizing initial with
    | nil => rfl
    | cons i rest ih =>
      have ownedAt := cover i (good i List.mem_cons_self)
      have different : p.toNat ≠ (physical + BitVec.ofNat 64 i).toNat := by
        intro eq
        exact outside ((BitVec.eq_of_toNat_eq eq) ▸ ownedAt)
      rw [List.foldl_cons, ih _ (fun j hj => good j (List.mem_cons_of_mem _ hj))]
      simp only [Std.ExtHashMap.getElem?_insert, beq_iff_eq, if_neg (Ne.symm different)]
  exact preserves s.mem (List.range width) (fun _ h => List.mem_range.mp h)

end Discv5.Model.NodeRemove.RISCV64
