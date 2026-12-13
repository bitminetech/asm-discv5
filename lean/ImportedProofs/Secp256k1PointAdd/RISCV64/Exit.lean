import ImportedProofs.Secp256k1PointAdd.RISCV64.Restore

namespace Discv5.Imported.Secp256k1PointAdd.RISCV64

set_option maxRecDepth 20000

open Secp256k1PointDouble (Point FieldElement prime montgomeryPoint montgomeryDecode
  prime_positive prime_le_radix residue_reduced b3_reduced b3_decodes montgomery_residue Valid)

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.Linked (Replay fragment_replay)
open Crypto.X25519.Invert.RISCV64 (execute observations dataGrants_append copy_prefix)
open Crypto.P256.ModPow.RISCV64 (copy_data run_allowed_after)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots frameSlot)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (writeWords_outside writeWords_word)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Secp256k1PointAffine.RISCV64 (read64_agree)

def resultSlots (s : CPU) := regionSlice (stack s) 384 96

theorem result_slots_base (s : CPU) : (resultSlots s).base = s.reg 2 - 560#64 + 352#64 := by
  rw [← frame_base, BitVec.add_assoc]
  rfl

def finish (s : CPU) := execute leave s

def published (s : CPU) := execute publish s

theorem output_copy {base : Addr} {inv : Invocation base} {s : CPU} {pc}
    (state : BodyState inv s pc) :
    let t := published s
    Crypto.X25519.Invert.RISCV64.CopyResult s t 2 9 352 0 12 := by
  apply copy_prefix s 2 9 352 0 2 4 12 (by decide) (by decide)
  intro i hi j
  rw [state.pointers.stack, state.pointers.output, BitVec.add_zero]
  apply caller_outside_delta _ inv.outputWrite.extent
  intro p
  apply inv.stackOutput _ ⟨?_, p⟩
  rw [← frame_base, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
  apply caller_region_contains_offset _ inv.stackRead.extent
  change 32 + (352 + 8 * i + j.val) < 592
  omega

theorem published_frame {base : Addr} {inv : Invocation base} {s : CPU} {pc}
    (state : BodyState inv s pc) (p : Addr) (outside : ¬ (destination inv.cpu).Contains p) :
    (published s).mem.cells p = s.mem.cells p := by
  rw [(output_copy state).memory, state.pointers.output, BitVec.add_zero]
  exact writeWords_outside _ _ _ _ _ (caller_outside_delta _ inv.outputWrite.extent _ outside)

theorem finish_replay {base : Addr} {inv : Invocation base} {s : CPU}
    (state : BodyState inv s (base + BitVec.ofNat 64 bodyEnd)) :
    Replay (familyAt base) s (observations leave s) (finish s) := by
  have copied := output_copy state
  have data : Crypto.X25519.Invert.RISCV64.DataGrants leave s := by
    rw [leave_shape, dataGrants_append]
    constructor
    · apply copy_data s 2 9 352 0 2 4 12 (by decide) (by decide)
      · intro i hi
        rw [state.pointers.stack, ← frame_base, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact state.grants _ (inv.stackRead.window _ (by omega) (by change 32 + (352 + 8 * i) + 8 ≤ 592; omega))
      · intro i hi
        rw [state.pointers.output]
        exact state.grants _ (inv.outputWrite.window _ (by omega) (by change 0 + 8 * i + 8 ≤ 96; omega))
    · apply restore_grants
      intro i hi
      change (Access.read ((published s).reg 2 + BitVec.ofNat 64 (448 + 8 * i)) .double).permitted (published s).mem = true
      rw [copied.regs 2 (by decide), state.pointers.stack, ← frame_base, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact run_allowed_after publish s _ (state.grants _ (inv.stackRead.window _ (by omega)
        (by change 32 + (448 + 8 * i) + 8 ≤ 592; omega)))
  exact fragment_replay leave_checked state.pc state.loaded (code_grants state.permits .wrapper) data

theorem finish_memory {base : Addr} {inv : Invocation base} {s : CPU} {pc}
    (state : BodyState inv s pc) :
    (finish s).mem = Crypto.HMACSHA256.ARM64.writeWords s.mem (destination inv.cpu).base
      (fun i => s.mem.read64 ((resultSlots inv.cpu).base + BitVec.ofNat 64 (8 * i))) 12 := by
  rw [show finish s = execute restore (published s) by
    unfold finish published; rw [leave_shape]; exact List.foldl_append, restore_memory, (output_copy state).memory,
    state.pointers.output, state.pointers.stack, BitVec.add_zero]
  congr 1
  funext i
  rw [result_slots_base, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem finish_abi {base : Addr} {inv : Invocation base} {s : CPU} {pc}
    (state : BodyState inv s pc)
    (saved : ∀ p, (spillRegion inv.cpu).Contains p → s.mem.cells p = (savedMemory inv.cpu).cells p) :
    (finish s).reg 2 = inv.cpu.reg 2 ∧ (finish s).pc = inv.cpu.reg 1 ∧
      (∀ slot ∈ frameSlots, (finish s).reg slot.register = inv.cpu.reg slot.register) := by
  have space : (published s).reg 2 = inv.cpu.reg 2 - 560#64 :=
    ((output_copy state).regs 2 (by decide)).trans state.pointers.stack
  have cells (p : Addr) (hit : (spillRegion inv.cpu).Contains p) :
      (published s).mem.cells p = (savedMemory inv.cpu).cells p := by
    exact (published_frame state p (fun bad => inv.stackOutput p
      ⟨regionSlice_inside _ _ _ inv.stackRead.extent (by decide : 480 + 104 ≤ 592) p hit, bad⟩)).trans
      (saved p hit)
  have assignment : ∀ slot ∈ frameSlots, slot.index < 13 ∧ frameSlot slot.index = slot := by decide +kernel
  have values (slot : FrameSlot) (hit : slot ∈ frameSlots) :
      (published s).mem.read64 ((published s).reg 2 + BitVec.ofNat 64 (448 + 8 * slot.index)) =
        inv.cpu.reg slot.register := by
    have addr : (published s).reg 2 + BitVec.ofNat 64 (448 + 8 * slot.index) =
        savedBase inv.cpu + BitVec.ofNat 64 (8 * slot.index) := by
      rw [space, savedBase, BitVec.ofNat_add, BitVec.add_assoc]
    rw [addr]
    have h : (published s).mem.read64 (savedBase inv.cpu + BitVec.ofNat 64 (8 * slot.index)) =
        (savedMemory inv.cpu).read64 (savedBase inv.cpu + BitVec.ofNat 64 (8 * slot.index)) := by
      apply read64_agree
      intro i hi
      apply cells
      rw [← saves_base, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ (regionSlice_valid _ _ _ inv.stackRead.extent (by decide : 480 + 104 ≤ 592)) _
        (by have := (assignment slot hit).1; change 8 * slot.index + i < 104; omega)
    rw [h]
    unfold savedMemory
    rw [writeWords_word _ _ _ 13 slot.index (assignment slot hit).1 (by decide), savedWords, (assignment slot hit).2]
  rw [show finish s = execute restore (published s) by
    unfold finish published; rw [leave_shape]; exact List.foldl_append]
  obtain ⟨frame, ret, regs⟩ := restores (published s) inv.cpu.reg values inv.returnAligned
  exact ⟨frame.trans (by rw [space, BitVec.sub_add_cancel]), ret, regs⟩

end Discv5.Imported.Secp256k1PointAdd.RISCV64
