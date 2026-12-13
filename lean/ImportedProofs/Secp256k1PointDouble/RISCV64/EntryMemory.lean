import ImportedProofs.Secp256k1PointDouble.RISCV64.EntryGrant

namespace Discv5.Imported.Secp256k1PointDouble.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.X25519.Invert.RISCV64 (execute copyPrefix CopyResult transfer_effect copy_prefix)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Secp256k1PointAffine.RISCV64 (read64_agree)
open ARM64 (initialMap)

theorem copy_pc (s : CPU) (src dst : Reg) (rd wr a b n : Nat) (other : dst ≠ 5#5) :
    (execute (copyPrefix src dst a b rd wr n) s).pc = s.pc + BitVec.ofNat 64 ((rd + wr) * n) := by
  induction n with
  | zero => change s.pc = s.pc + 0#64; rw [BitVec.add_zero]
  | succ n ih =>
    rw [copyPrefix, show ∀ xs ys, execute (xs ++ ys) s = execute ys (execute xs s) from fun _ _ => List.foldl_append,
      (transfer_effect _ _ _ _ _ _ _ other).1, ih, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]

theorem opened_pc (s : CPU) : (openedAt s).pc = s.pc + 46#64 := by
  rw [show openedAt s = execute setup (execute spill s) from List.foldl_append,
    (setup_effect _).pc, spill_pc, BitVec.add_assoc]
  rfl

theorem entered_copy {base : Addr} (inv : Invocation base) :
    CopyResult (openedAt inv.cpu) (enteredAt inv.cpu) 11 2 0 0 12 := by
  rw [show enteredAt inv.cpu = execute capture (openedAt inv.cpu) by
    unfold enteredAt openedAt; rw [entry_shape]; exact List.foldl_append]
  exact copy_prefix (openedAt inv.cpu) 11 2 0 0 4 2 12 (by decide) (by decide) (capture_separate inv)

theorem entered_pointers {base : Addr} (inv : Invocation base) : Pointers inv (enteredAt inv.cpu) := by
  have p := opened_pointers inv
  have saved := (entered_copy inv).regs
  exact ⟨(saved 2 (by decide)).trans p.stack, (saved 9 (by decide)).trans p.output,
    (saved 26 (by decide)).trans p.b3, (saved 27 (by decide)).trans p.modulus⟩

theorem entry_pc (s : CPU) : (enteredAt s).pc = s.pc + 118#64 := by
  have split : enteredAt s = execute capture (openedAt s) := by
    unfold enteredAt openedAt
    rw [entry_shape]
    exact List.foldl_append
  rw [split, capture, copy_pc _ _ _ _ _ _ _ _ (by decide), opened_pc, BitVec.add_assoc]
  rfl

theorem opened_outside {base : Addr} (inv : Invocation base) (p : Addr)
    (outside : ¬ (spillRegion inv.cpu).Contains p) : (openedAt inv.cpu).mem.cells p = inv.cpu.mem.cells p := by
  rw [opened_memory, savedMemory, ← saves_base]
  exact writeWords_outside _ _ _ _ _ (caller_outside_delta _ (regionSlice_valid _ _ _
    inv.stackRead.extent (by decide : 320 + 104 ≤ 432)) _ outside)

theorem entered_outside_capture {base : Addr} (inv : Invocation base) (p : Addr)
    (outside : ¬ (captureRegion inv.cpu).Contains p) :
    (enteredAt inv.cpu).mem.cells p = (openedAt inv.cpu).mem.cells p := by
  rw [(entered_copy inv).memory, BitVec.add_zero, (opened_pointers inv).stack, ← capture_base]
  exact writeWords_outside _ _ _ _ _ (caller_outside_delta _ (regionSlice_valid _ _ _
    inv.stackRead.extent (by decide : 32 + 96 ≤ 432)) _ outside)

theorem entered_outside_stack {base : Addr} (inv : Invocation base) (p : Addr)
    (outside : ¬ (stack inv.cpu).Contains p) : (enteredAt inv.cpu).mem.cells p = inv.cpu.mem.cells p := by
  exact (entered_outside_capture inv p (fun h => outside
    (regionSlice_inside _ _ _ inv.stackRead.extent (by decide : 32 + 96 ≤ 432) p h))).trans
    (opened_outside inv p (fun h => outside
      (regionSlice_inside _ _ _ inv.stackRead.extent (by decide : 320 + 104 ≤ 432) p h)))

theorem entered_spill {base : Addr} (inv : Invocation base) (p : Addr)
    (hit : (spillRegion inv.cpu).Contains p) : (enteredAt inv.cpu).mem.cells p = (savedMemory inv.cpu).cells p := by
  rw [← opened_memory]
  exact entered_outside_capture inv p (fun bad =>
    regionSlices_disjoint (stack inv.cpu) 32 96 320 104 inv.stackRead.extent
      (by decide : 32 + 96 ≤ 320) (by decide : 320 + 104 ≤ 432) p ⟨bad, hit⟩)

theorem opened_read {base : Addr} (inv : Invocation base) {off : Nat} (fit : off + 8 ≤ 96) :
    (openedAt inv.cpu).mem.read64 ((source inv.cpu).base + BitVec.ofNat 64 off) =
      inv.cpu.mem.read64 ((source inv.cpu).base + BitVec.ofNat 64 off) := by
  apply read64_agree
  intro i hi
  apply opened_outside
  intro hit
  apply inv.stackInput _ ⟨regionSlice_inside _ _ _ inv.stackRead.extent (by decide : 320 + 104 ≤ 432) _ hit, ?_⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ inv.inputRead.extent _ (by change off + i < 96; omega)

theorem entered_value {base : Addr} (inv : Invocation base) (index : Nat) (fits : index + 4 ≤ 12) :
    ValueAt (enteredAt inv.cpu).mem ((captureRegion inv.cpu).base + BitVec.ofNat 64 (8 * index)) =
      ValueAt inv.cpu.mem ((source inv.cpu).base + BitVec.ofNat 64 (8 * index)) := by
  have memory := (entered_copy inv).memory
  rw [opened_source, (opened_pointers inv).stack, ← capture_base, BitVec.add_zero] at memory
  have copied := copied_value memory index fits
  rw [Nat.zero_add] at copied
  rw [copied]
  have word (i : Nat) (hi : i < 4) :
      (openedAt inv.cpu).mem.read64 ((source inv.cpu).base + BitVec.ofNat 64 (8 * index) + BitVec.ofNat 64 (8 * i)) =
        inv.cpu.mem.read64 ((source inv.cpu).base + BitVec.ofNat 64 (8 * index) + BitVec.ofNat 64 (8 * i)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact opened_read inv (by omega)
  change (Crypto.P256.ModAdd.RISCV64.readLimbs (openedAt inv.cpu).mem
    ((source inv.cpu).base + BitVec.ofNat 64 (8 * index))).value = _
  unfold ValueAt Crypto.P256.ModAdd.RISCV64.readLimbs
  rw [opened_read inv (by omega), word 1 (by decide), word 2 (by decide), word 3 (by decide)]

attribute [local irreducible] enteredAt ValueAt

theorem entry_state {base : Addr} (inv : Invocation base) :
    BodyState inv (enteredAt inv.cpu) (base + BitVec.ofNat 64 bodyStart) ∧
      LocalView inv.cpu (enteredAt inv.cpu).mem (initialMap (pointAt inv.cpu.mem (source inv.cpu).base)) := by
  have run := entry_replay inv
  refine ⟨⟨by rw [entry_pc, inv.pc]; rfl, entered_pointers inv, run.keeps_code inv.loaded,
    run.keeps_permissions, run.keeps_access, entered_outside_stack inv⟩, ?_⟩
  intro slot v selected
  cases slot <;> simp only [initialMap, Option.some.injEq] at selected
  all_goals try contradiction
  all_goals
    subst v
    unfold slotValue
    rw [slot_base, ← capture_base]
  case x =>
    have h := entered_value inv 0 (by decide)
    change ValueAt (enteredAt inv.cpu).mem ((captureRegion inv.cpu).base + 0#64) = _ at h
    rw [BitVec.add_zero, BitVec.add_zero] at h
    change ValueAt (enteredAt inv.cpu).mem ((captureRegion inv.cpu).base + 0#64) < prime ∧
      montgomeryDecode (ValueAt (enteredAt inv.cpu).mem ((captureRegion inv.cpu).base + 0#64)) = _
    rw [BitVec.add_zero, h]
    exact ⟨inv.xReduced, rfl⟩
  case y =>
    have h := entered_value inv 4 (by decide)
    change ValueAt (enteredAt inv.cpu).mem ((captureRegion inv.cpu).base + 32#64) = _ at h
    change ValueAt (enteredAt inv.cpu).mem ((captureRegion inv.cpu).base + 32#64) < prime ∧
      montgomeryDecode (ValueAt (enteredAt inv.cpu).mem ((captureRegion inv.cpu).base + 32#64)) = _
    rw [h]
    exact ⟨inv.yReduced, rfl⟩
  case z =>
    have h := entered_value inv 8 (by decide)
    change ValueAt (enteredAt inv.cpu).mem ((captureRegion inv.cpu).base + 64#64) = _ at h
    change ValueAt (enteredAt inv.cpu).mem ((captureRegion inv.cpu).base + 64#64) < prime ∧
      montgomeryDecode (ValueAt (enteredAt inv.cpu).mem ((captureRegion inv.cpu).base + 64#64)) = _
    rw [h]
    exact ⟨inv.zReduced, rfl⟩

end Discv5.Imported.Secp256k1PointDouble.RISCV64
