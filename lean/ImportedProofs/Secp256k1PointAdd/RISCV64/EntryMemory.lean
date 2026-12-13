import ImportedProofs.Secp256k1PointAdd.RISCV64.EntryGrant
import ImportedProofs.Secp256k1PointDouble.RISCV64.EntryMemory

namespace Discv5.Imported.Secp256k1PointAdd.RISCV64

open Secp256k1PointDouble (prime montgomeryDecode)
open Secp256k1PointDouble.RISCV64 (copy_pc)
open Crypto.RISCV64 (CPU Addr Memory Reg)
open Crypto.X25519.Invert.RISCV64 (execute)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta)
open Secp256k1PointAffine.RISCV64 (limbs_region)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open ARM64 (initialMap)

set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

theorem opened_pc (s : CPU) : (openedAt s).pc = s.pc + 58#64 := by
  rw [show openedAt s = execute setup (execute spill s) from List.foldl_append,
    (setup_effect _).pc, spill_pc, BitVec.add_assoc]
  rfl

theorem entry_split (s : CPU) :
    enteredAt s = capturedAt .second (capturedAt .first (openedAt s)) := by
  simp only [enteredAt, openedAt, capturedAt, entry_shape, capture]
  exact List.foldl_append.trans List.foldl_append

theorem entered_pointers {base : Addr} (inv : Invocation base) : Pointers inv (enteredAt inv.cpu) := by
  have p := opened_pointers inv
  have keep (r : Reg) (hr : r ≠ 5#5) : (enteredAt inv.cpu).reg r = (openedAt inv.cpu).reg r := by
    rw [entry_split]
    exact ((second_capture inv).regs r hr).trans ((first_capture inv).regs r hr)
  exact ⟨(keep 2 (by decide)).trans p.stack, (keep 9 (by decide)).trans p.output,
    (keep 26 (by decide)).trans p.b3, (keep 27 (by decide)).trans p.modulus⟩

theorem entry_pc (s : CPU) : (enteredAt s).pc = s.pc + 202#64 := by
  rw [entry_split]
  unfold capturedAt captureSide
  rw [copy_pc _ _ _ _ _ _ _ _ (by decide), copy_pc _ _ _ _ _ _ _ _ (by decide),
    opened_pc, BitVec.add_assoc, BitVec.add_assoc]
  rfl

theorem opened_outside {base : Addr} (inv : Invocation base) (p : Addr)
    (outside : ¬ (spillRegion inv.cpu).Contains p) : (openedAt inv.cpu).mem.cells p = inv.cpu.mem.cells p := by
  rw [opened_memory, savedMemory, ← saves_base]
  exact writeWords_outside _ _ _ _ _ (caller_outside_delta _ (regionSlice_valid _ _ _
    inv.stackRead.extent (by decide : 480 + 104 ≤ 592)) _ outside)

theorem first_memory {base : Addr} (inv : Invocation base) :
    let s := openedAt inv.cpu
    (capturedAt .first s).mem = Crypto.HMACSHA256.ARM64.writeWords s.mem (captureRegion inv.cpu .first).base
      (fun i => s.mem.read64 ((source inv.cpu .first).base + BitVec.ofNat 64 (0 + 8 * i))) 12 := by
  have eq := (first_capture inv).memory
  rwa [opened_source _ .first, (opened_pointers inv).stack, ← capture_base] at eq

theorem second_memory {base : Addr} (inv : Invocation base) :
    let s := capturedAt .first (openedAt inv.cpu)
    (capturedAt .second s).mem = Crypto.HMACSHA256.ARM64.writeWords s.mem (captureRegion inv.cpu .second).base
      (fun i => s.mem.read64 ((source inv.cpu .second).base + BitVec.ofNat 64 (0 + 8 * i))) 12 := by
  have eq := (second_capture inv).memory
  have stack := ((first_capture inv).regs 2 (by decide)).trans (opened_pointers inv).stack
  have input := ((first_capture inv).regs 12 (by decide)).trans (opened_source inv.cpu .second)
  change (capturedAt .first (openedAt inv.cpu)).reg Input.second.register = _ at input
  change (capturedAt .second (capturedAt .first (openedAt inv.cpu))).mem = _
  rw [eq, stack, input, ← capture_base]

theorem first_outside {base : Addr} (inv : Invocation base) (p : Addr)
    (outside : ¬ (captureRegion inv.cpu .first).Contains p) :
    (capturedAt .first (openedAt inv.cpu)).mem.cells p = (openedAt inv.cpu).mem.cells p := by
  rw [first_memory inv]
  exact writeWords_outside _ _ _ _ _ (caller_outside_delta _ (capture_valid inv .first) _ outside)

theorem second_outside {base : Addr} (inv : Invocation base) (p : Addr)
    (outside : ¬ (captureRegion inv.cpu .second).Contains p) :
    (enteredAt inv.cpu).mem.cells p = (capturedAt .first (openedAt inv.cpu)).mem.cells p := by
  rw [entry_split, second_memory inv]
  exact writeWords_outside _ _ _ _ _ (caller_outside_delta _ (capture_valid inv .second) _ outside)

theorem entered_outside_stack {base : Addr} (inv : Invocation base) (p : Addr)
    (outside : ¬ (stack inv.cpu).Contains p) : (enteredAt inv.cpu).mem.cells p = inv.cpu.mem.cells p :=
  (second_outside inv p (fun h => outside (capture_inside inv .second p h))).trans
    ((first_outside inv p (fun h => outside (capture_inside inv .first p h))).trans
      (opened_outside inv p (fun h => outside
        (regionSlice_inside _ _ _ inv.stackRead.extent (by decide : 480 + 104 ≤ 592) p h))))

theorem entered_spill {base : Addr} (inv : Invocation base) (p : Addr)
    (hit : (spillRegion inv.cpu).Contains p) :
    (enteredAt inv.cpu).mem.cells p = (savedMemory inv.cpu).cells p := by
  have apart (input : Input) : ¬ (captureRegion inv.cpu input).Contains p := by
    intro bad
    have disjoint : (captureRegion inv.cpu input).Disjoint (spillRegion inv.cpu) :=
      regionSlices_disjoint _ (32 + input.offset) 96 480 104 inv.stackRead.extent
        (by cases input <;> decide) (by decide : 480 + 104 ≤ 592)
    exact disjoint p ⟨bad, hit⟩
  rw [← opened_memory]
  exact (second_outside inv p (apart .second)).trans (first_outside inv p (apart .first))

private theorem agree_value {s t : Memory} {a : Crypto.Baseline.Region}
    (valid : a.Valid) (i : Nat) (fits : i + 32 ≤ a.bytes)
    (same : ∀ p, a.Contains p → s.cells p = t.cells p) :
    ValueAt s (a.base + BitVec.ofNat 64 i) = ValueAt t (a.base + BitVec.ofNat 64 i) := by
  have view : (regionSlice a i 32).Valid := regionSlice_valid _ _ _ valid fits
  have limbs : readLimbs s (regionSlice a i 32).base = readLimbs t (regionSlice a i 32).base :=
    limbs_region (r := regionSlice a i 32) rfl view
      (fun p hit => same p (regionSlice_inside _ _ _ valid fits p hit))
  unfold ValueAt
  change (readLimbs s (regionSlice a i 32).base).value =
    (readLimbs t (regionSlice a i 32).base).value
  rw [limbs]

attribute [local irreducible] enteredAt openedAt capturedAt ValueAt

theorem entered_value {base : Addr} (inv : Invocation base) (input : Input) (index : Nat)
    (fits : index + 4 ≤ 12) :
    ValueAt (enteredAt inv.cpu).mem ((captureRegion inv.cpu input).base + BitVec.ofNat 64 (8 * index)) =
      ValueAt inv.cpu.mem ((source inv.cpu input).base + BitVec.ofNat 64 (8 * index)) := by
  have initial := agree_value (s := (openedAt inv.cpu).mem) (t := inv.cpu.mem) (inv.inputRead input).extent (8 * index) (by change 8 * index + 32 ≤ 96; omega)
    (fun p (inside : (source inv.cpu input).Contains p) => opened_outside inv p
      (fun hit => inv.stackInput input p
        ⟨regionSlice_inside _ _ _ inv.stackRead.extent (by decide : 480 + 104 ≤ 592) p hit,
         inside⟩))
  cases input with
  | first =>
    have apart : (captureRegion inv.cpu .first).Disjoint (captureRegion inv.cpu .second) :=
      regionSlices_disjoint _ 32 96 128 96 inv.stackRead.extent (by decide) (by decide : 128 + 96 ≤ 592)
    have kept := agree_value (s := (enteredAt inv.cpu).mem)
      (t := (capturedAt .first (openedAt inv.cpu)).mem) (capture_valid inv .first) (8 * index) (by change 8 * index + 32 ≤ 96; omega)
      (fun p hit => second_outside inv p (fun bad => apart p ⟨hit, bad⟩))
    have copied := copied_value (first_memory inv) index fits
    rw [Nat.zero_add] at copied
    exact kept.trans (copied.trans initial)
  | second =>
    have kept := agree_value (s := (capturedAt .first (openedAt inv.cpu)).mem)
      (t := (openedAt inv.cpu).mem) (inv.inputRead .second).extent (8 * index) (by change 8 * index + 32 ≤ 96; omega)
      (fun p (hit : (source inv.cpu .second).Contains p) => first_outside inv p
        (fun bad => inv.stackInput .second p ⟨capture_inside inv .first p bad, hit⟩))
    rw [entry_split]
    have copied := copied_value (second_memory inv) index fits
    rw [Nat.zero_add] at copied
    exact copied.trans (kept.trans initial)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem entry_state {base : Addr} (inv : Invocation base) :
    BodyState inv (enteredAt inv.cpu) (base + BitVec.ofNat 64 bodyStart) ∧
      LocalView inv.cpu (enteredAt inv.cpu).mem (initialMap
        (pointAt inv.cpu.mem (source inv.cpu .first).base)
        (pointAt inv.cpu.mem (source inv.cpu .second).base)) := by
  have run := entry_replay inv
  refine ⟨⟨by rw [entry_pc, inv.pc]; rfl, entered_pointers inv, run.keeps_code inv.loaded,
    run.keeps_permissions, run.keeps_access, entered_outside_stack inv⟩, ?_⟩
  intro slot v selected
  cases slot <;> simp only [initialMap, Option.some.injEq] at selected
  all_goals try contradiction
  all_goals
    subst v
    unfold slotValue
    rw [slot_base]
  case x1 =>
    have value := entered_value inv .first 0 (by decide)
    rw [capture_base, BitVec.add_assoc, ← BitVec.ofNat_add] at value
    change ValueAt (enteredAt inv.cpu).mem (inv.cpu.reg 2 - 560#64 + 0#64) =
      ValueAt inv.cpu.mem ((source inv.cpu .first).base + 0#64) at value
    rw [show Slot.x1.offset = 0 by rfl, value]
    rw [BitVec.add_zero]
    exact ⟨inv.xReduced .first, rfl⟩
  case y1 =>
    have value := entered_value inv .first 4 (by decide)
    rw [capture_base, BitVec.add_assoc, ← BitVec.ofNat_add] at value
    change ValueAt (enteredAt inv.cpu).mem (inv.cpu.reg 2 - 560#64 + 32#64) =
      ValueAt inv.cpu.mem ((source inv.cpu .first).base + 32#64) at value
    rw [show Slot.y1.offset = 32 by rfl, value]
    exact ⟨inv.yReduced .first, rfl⟩
  case z1 =>
    have value := entered_value inv .first 8 (by decide)
    rw [capture_base, BitVec.add_assoc, ← BitVec.ofNat_add] at value
    change ValueAt (enteredAt inv.cpu).mem (inv.cpu.reg 2 - 560#64 + 64#64) =
      ValueAt inv.cpu.mem ((source inv.cpu .first).base + 64#64) at value
    rw [show Slot.z1.offset = 64 by rfl, value]
    exact ⟨inv.zReduced .first, rfl⟩
  case x2 =>
    have value := entered_value inv .second 0 (by decide)
    rw [capture_base, BitVec.add_assoc, ← BitVec.ofNat_add] at value
    change ValueAt (enteredAt inv.cpu).mem (inv.cpu.reg 2 - 560#64 + 96#64) =
      ValueAt inv.cpu.mem ((source inv.cpu .second).base + 0#64) at value
    rw [show Slot.x2.offset = 96 by rfl, value]
    rw [BitVec.add_zero]
    exact ⟨inv.xReduced .second, rfl⟩
  case y2 =>
    have value := entered_value inv .second 4 (by decide)
    rw [capture_base, BitVec.add_assoc, ← BitVec.ofNat_add] at value
    change ValueAt (enteredAt inv.cpu).mem (inv.cpu.reg 2 - 560#64 + 128#64) =
      ValueAt inv.cpu.mem ((source inv.cpu .second).base + 32#64) at value
    rw [show Slot.y2.offset = 128 by rfl, value]
    exact ⟨inv.yReduced .second, rfl⟩
  case z2 =>
    have value := entered_value inv .second 8 (by decide)
    rw [capture_base, BitVec.add_assoc, ← BitVec.ofNat_add] at value
    change ValueAt (enteredAt inv.cpu).mem (inv.cpu.reg 2 - 560#64 + 160#64) =
      ValueAt inv.cpu.mem ((source inv.cpu .second).base + 64#64) at value
    rw [show Slot.z2.offset = 160 by rfl, value]
    exact ⟨inv.zReduced .second, rfl⟩

end Discv5.Imported.Secp256k1PointAdd.RISCV64
