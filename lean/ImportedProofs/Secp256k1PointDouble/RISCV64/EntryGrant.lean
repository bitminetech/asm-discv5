import ImportedProofs.Secp256k1PointDouble.RISCV64.Spill
import ImportedProofs.Secp256k1PointDouble.RISCV64.Admission

namespace Discv5.Imported.Secp256k1PointDouble.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.X25519.Invert.RISCV64 (Op execute DataGrants dataGrants_append observations copy_prefix)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.P256.ModPow.RISCV64 (copy_data run_allowed_after allowed_after)
open Crypto.RISCV64.Linked (Replay fragment_replay)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open ARM64 (initialMap)

private theorem slot_bound : ∀ slot ∈ frameSlots, slot.index < 13 := by decide +kernel

private theorem save_data (slots : List FrameSlot) (s : CPU)
    (granted : ∀ slot ∈ slots,
      (Access.write (s.reg 2 + BitVec.ofNat 64 (288 + 8 * slot.index)) .double).permitted s.mem = true) :
    DataGrants (slots.map save) s := by
  induction slots generalizing s with
  | nil => trivial
  | cons slot rest ih =>
    let op := save slot
    change ((op.accesses s).drop 1).all (Access.permitted s.mem) = true ∧
      DataGrants (rest.map save) (op.step s)
    refine ⟨?_, ih _ ?_⟩
    · change (Access.write (s.reg 2 + BitVec.ofNat 64 (288 + 8 * slot.index)) .double).permitted s.mem && true = true
      exact Bool.and_eq_true_iff.mpr ⟨granted slot List.mem_cons_self, rfl⟩
    · intro next member
      change (Access.write (s.reg 2 + BitVec.ofNat 64 (288 + 8 * next.index)) .double).permitted
        (op.step s).mem = true
      exact allowed_after op s _ (granted _ (List.mem_cons_of_mem _ member))

theorem spill_grants {base : Addr} (inv : Invocation base) : DataGrants spill inv.cpu := by
  rw [spill]
  refine ⟨rfl, save_data frameSlots (reserve.step inv.cpu) ?_⟩
  intro slot hit
  rw [reserve_stack, show (reserve.step inv.cpu).mem = inv.cpu.mem from rfl]
  have p : inv.cpu.reg 2 - 400#64 + BitVec.ofNat 64 (288 + 8 * slot.index) =
      (stack inv.cpu).base + BitVec.ofNat 64 (320 + 8 * slot.index) := by
    rw [← frame_base, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2; omega
  rw [p]
  have fit := slot_bound slot hit
  exact inv.stackWrite.window _ (by omega) (by change 320 + 8 * slot.index + 8 ≤ 432; omega)

private theorem setup_data (s : CPU) : DataGrants setup s := ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩

def openedAt (s : CPU) := execute (spill ++ setup) s

def enteredAt (s : CPU) := execute entry s

theorem opened_pointers {base : Addr} (inv : Invocation base) : Pointers inv (openedAt inv.cpu) := by
  have e := setup_effect (execute spill inv.cpu)
  have expanded : openedAt inv.cpu = execute setup (execute spill inv.cpu) := List.foldl_append
  rw [expanded]
  exact ⟨e.sp.trans (spill_stack _), e.output.trans (spill_register _ _ (by decide)),
    e.b3.trans (by rw [spill_pc, inv.pc, BitVec.add_assoc]; rfl),
    e.modulus.trans (by rw [spill_pc, inv.pc, BitVec.add_assoc]; rfl)⟩

theorem opened_source (s : CPU) : (openedAt s).reg 11 = s.reg 11 := by
  rw [show openedAt s = execute setup (execute spill s) from List.foldl_append]
  exact (setup_effect _).source.trans (spill_register _ _ (by decide))

theorem opened_memory (s : CPU) : (openedAt s).mem = savedMemory s := by
  rw [show openedAt s = execute setup (execute spill s) from List.foldl_append]
  exact (setup_effect _).memory.trans (spill_memory s)

def captureRegion (s : CPU) := regionSlice (stack s) 32 96

theorem capture_base (s : CPU) : (captureRegion s).base = s.reg 2 - 400#64 := frame_base s

theorem saves_base (s : CPU) : (spillRegion s).base = savedBase s := by
  rw [savedBase, ← frame_base, BitVec.add_assoc]
  rfl

theorem capture_separate {base : Addr} (inv : Invocation base) :
    ∀ i < 12, ∀ j : Fin 8, 8 * 12 ≤
      (((openedAt inv.cpu).reg 11 + BitVec.ofNat 64 (0 + 8 * i) + BitVec.ofNat 64 j.val) -
        ((openedAt inv.cpu).reg 2 + BitVec.ofNat 64 0)).toNat := by
  intro i hi j
  rw [opened_source, (opened_pointers inv).stack, ← capture_base, BitVec.add_zero]
  apply caller_outside_delta _ (regionSlice_valid _ _ _ inv.stackRead.extent (by decide : 32 + 96 ≤ 432))
  intro p
  apply inv.stackInput _ ⟨regionSlice_inside _ _ _ inv.stackRead.extent (by decide : 32 + 96 ≤ 432) _ p, ?_⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ inv.inputRead.extent _ (by change 0 + 8 * i + j.val < 96; omega)

theorem capture_grants {base : Addr} (inv : Invocation base) : DataGrants capture (openedAt inv.cpu) := by
  apply copy_data _ 11 2 0 0 4 2 12 (by decide) (by decide)
  · intro i hi
    rw [opened_source]
    exact run_allowed_after _ inv.cpu _ (inv.inputRead.window _ (by omega)
      (by change 0 + 8 * i + 8 ≤ 96; omega))
  · intro i hi
    rw [(opened_pointers inv).stack, ← frame_base, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact run_allowed_after _ inv.cpu _ (inv.stackWrite.window _ (by omega)
      (by change 32 + (0 + 8 * i) + 8 ≤ 432; omega))

theorem entry_replay {base : Addr} (inv : Invocation base) :
    Replay (familyAt base) inv.cpu (observations entry inv.cpu) (enteredAt inv.cpu) := by
  have data : DataGrants entry inv.cpu := by
    rw [entry_shape, dataGrants_append, dataGrants_append]
    exact ⟨⟨spill_grants inv, setup_data _⟩, capture_grants inv⟩
  apply fragment_replay entry_checked _ inv.loaded (code_grants (inv := inv) (fun _ => rfl) .wrapper) data
  change inv.cpu.pc = base + 0#64
  rw [BitVec.add_zero]
  exact inv.pc

end Discv5.Imported.Secp256k1PointDouble.RISCV64
