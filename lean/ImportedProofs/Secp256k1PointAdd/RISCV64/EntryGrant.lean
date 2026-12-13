import ImportedProofs.Secp256k1PointAdd.RISCV64.Spill
import ImportedProofs.Secp256k1PointAdd.RISCV64.Admission

namespace Discv5.Imported.Secp256k1PointAdd.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg)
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
      (Access.write (s.reg 2 + BitVec.ofNat 64 (448 + 8 * slot.index)) .double).permitted s.mem = true) :
    DataGrants (slots.map save) s := by
  induction slots generalizing s with
  | nil => trivial
  | cons slot rest ih =>
    let op := save slot
    change ((op.accesses s).drop 1).all (Access.permitted s.mem) = true ∧
      DataGrants (rest.map save) (op.step s)
    refine ⟨?_, ih _ ?_⟩
    · change (Access.write (s.reg 2 + BitVec.ofNat 64 (448 + 8 * slot.index)) .double).permitted s.mem && true = true
      exact Bool.and_eq_true_iff.mpr ⟨granted slot List.mem_cons_self, rfl⟩
    · intro next member
      change (Access.write (s.reg 2 + BitVec.ofNat 64 (448 + 8 * next.index)) .double).permitted
        (op.step s).mem = true
      exact allowed_after op s _ (granted _ (List.mem_cons_of_mem _ member))

theorem spill_grants {base : Addr} (inv : Invocation base) : DataGrants spill inv.cpu := by
  rw [spill]
  refine ⟨rfl, save_data frameSlots (reserve.step inv.cpu) ?_⟩
  intro slot hit
  rw [reserve_stack, show (reserve.step inv.cpu).mem = inv.cpu.mem from rfl]
  have p : inv.cpu.reg 2 - 560#64 + BitVec.ofNat 64 (448 + 8 * slot.index) =
      (stack inv.cpu).base + BitVec.ofNat 64 (480 + 8 * slot.index) := by
    rw [← frame_base, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2; omega
  rw [p]
  have fit := slot_bound slot hit
  exact inv.stackWrite.window _ (by omega) (by change 480 + 8 * slot.index + 8 ≤ 592; omega)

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

theorem opened_source (s : CPU) (input : Input) :
    (openedAt s).reg input.register = (source s input).base := by
  rw [show openedAt s = execute setup (execute spill s) from List.foldl_append]
  cases input with
  | first => exact (setup_effect _).source.trans (spill_register _ _ (by decide))
  | second => exact (setup_effect _).source₂.trans (spill_register _ _ (by decide))

theorem opened_memory (s : CPU) : (openedAt s).mem = savedMemory s := by
  rw [show openedAt s = execute setup (execute spill s) from List.foldl_append]
  exact (setup_effect _).memory.trans (spill_memory s)

def capturedAt (input : Input) (s : CPU) := execute (captureSide input) s

def captureRegion (s : CPU) (input : Input) := regionSlice (stack s) (32 + input.offset) 96

theorem capture_base (s : CPU) (input : Input) :
    (captureRegion s input).base = s.reg 2 - 560#64 + BitVec.ofNat 64 input.offset := by
  change (stack s).base + BitVec.ofNat 64 (32 + input.offset) = _
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, frame_base]

theorem capture_valid {base : Addr} (inv : Invocation base) (input : Input) :
    (captureRegion inv.cpu input).Valid :=
  regionSlice_valid _ _ _ inv.stackRead.extent (by change 32 + input.offset + 96 ≤ 592; cases input <;> decide)

theorem capture_inside {base : Addr} (inv : Invocation base) (input : Input) :
    ∀ p, (captureRegion inv.cpu input).Contains p → (stack inv.cpu).Contains p :=
  regionSlice_inside _ _ _ inv.stackRead.extent (by change 32 + input.offset + 96 ≤ 592; cases input <;> decide)

theorem saves_base (s : CPU) : (spillRegion s).base = savedBase s := by
  rw [savedBase, ← frame_base, BitVec.add_assoc]
  rfl

private theorem source_not_temp (input : Input) : input.register ≠ 5#5 := by
  cases input <;> decide

theorem capture_copy {base : Addr} (inv : Invocation base) (input : Input) (s : CPU)
    (src : s.reg input.register = (source inv.cpu input).base)
    (sp : s.reg 2 = inv.cpu.reg 2 - 560#64) :
    Crypto.X25519.Invert.RISCV64.CopyResult s (capturedAt input s)
      input.register 2 0 input.offset 12 := by
  apply copy_prefix s input.register 2 0 input.offset 4 2 12 (source_not_temp input) (by decide)
  intro i hi j
  rw [src, sp, ← capture_base]
  apply caller_outside_delta _ (capture_valid inv input)
  intro p
  apply inv.stackInput input _ ⟨capture_inside inv input _ p, ?_⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ (inv.inputRead input).extent _ (by
    have := j.isLt
    change 0 + 8 * i + j.val < 96
    omega)

theorem first_capture {base : Addr} (inv : Invocation base) :
    Crypto.X25519.Invert.RISCV64.CopyResult (openedAt inv.cpu)
      (capturedAt .first (openedAt inv.cpu)) Input.first.register 2 0 Input.first.offset 12 :=
  capture_copy inv .first (openedAt inv.cpu) (opened_source _ .first) (opened_pointers inv).stack

theorem second_capture {base : Addr} (inv : Invocation base) :
    Crypto.X25519.Invert.RISCV64.CopyResult (capturedAt .first (openedAt inv.cpu))
      (capturedAt .second (capturedAt .first (openedAt inv.cpu))) Input.second.register 2 0 Input.second.offset 12 :=
  capture_copy inv .second (capturedAt .first (openedAt inv.cpu))
    (((first_capture inv).regs 12 (by decide)).trans (opened_source _ .second))
    (((first_capture inv).regs 2 (by decide)).trans (opened_pointers inv).stack)

theorem capture_side_grants {base : Addr} (inv : Invocation base) (input : Input) (s : CPU)
    (src : s.reg input.register = (source inv.cpu input).base)
    (sp : s.reg 2 = inv.cpu.reg 2 - 560#64)
    (rights : ∀ a : Access, a.permitted inv.cpu.mem = true → a.permitted s.mem = true) :
    DataGrants (captureSide input) s := by
  apply copy_data _ input.register 2 0 input.offset 4 2 12 (source_not_temp input) (by decide)
  · intro i hi
    rw [src]
    exact rights _ ((inv.inputRead input).window _ (by omega) (by change 0 + 8 * i + 8 ≤ 96; omega))
  · intro i hi
    rw [sp, ← frame_base, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact rights _ (inv.stackWrite.window _ (by cases input <;> (simp [Input.offset]; try omega)) (by
      change 32 + (input.offset + 8 * i) + 8 ≤ 592
      cases input <;> simp [Input.offset] <;> omega))

theorem capture_grants {base : Addr} (inv : Invocation base) : DataGrants capture (openedAt inv.cpu) := by
  rw [capture, dataGrants_append]
  refine ⟨capture_side_grants inv .first _ (opened_source _ .first) (opened_pointers inv).stack
    (fun a => run_allowed_after _ inv.cpu a), ?_⟩
  exact capture_side_grants inv .second _
    (((first_capture inv).regs 12 (by decide)).trans (opened_source _ .second))
    (((first_capture inv).regs 2 (by decide)).trans (opened_pointers inv).stack)
    (fun a allowed => run_allowed_after (captureSide .first) (openedAt inv.cpu) a
      (run_allowed_after _ inv.cpu a allowed))

theorem entry_replay {base : Addr} (inv : Invocation base) :
    Replay (familyAt base) inv.cpu (observations entry inv.cpu) (enteredAt inv.cpu) := by
  have data : DataGrants entry inv.cpu := by
    rw [entry_shape, dataGrants_append, dataGrants_append]
    exact ⟨⟨spill_grants inv, setup_data _⟩, capture_grants inv⟩
  apply fragment_replay entry_checked _ inv.loaded (code_grants (inv := inv) (fun _ => rfl) .wrapper) data
  change inv.cpu.pc = base + 0#64
  rw [BitVec.add_zero]
  exact inv.pc

end Discv5.Imported.Secp256k1PointAdd.RISCV64
