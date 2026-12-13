import ImportedProofs.Secp256k1PointMul.RISCV64.RoundState
import Proofs.X25519Invert.RISCV64Platform

namespace Discv5.Imported.Secp256k1PointMul.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access Memory)
open Crypto.RISCV64.Linked (Replay fragment_replay)
open Crypto.X25519.Invert.RISCV64 (execute observations copy_prefix)
open Crypto.P256.ModPow.RISCV64 (Readable Writable copy_data)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots frameSlot)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside writeWords_word)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Secp256k1PointDouble (montgomeryPoint prime)
open Secp256k1PointAdd (affine)
open Secp256k1PointDouble.RISCV64 (copy_pc copied_value restore_grants restore_memory restores savedMemory savedBase savedWords)

set_option maxRecDepth 16000

def publishedAt (s : CPU) := execute publish s
def returnedAt (s : CPU) := execute unwind (publishedAt s)
def exitEvents (s : CPU) := observations publish s ++ observations unwind (publishedAt s)

structure Returned {base : Addr} (inv : Invocation base) (s : CPU) : Prop where
  result : Accumulates (pointAt inv.cpu.mem (source inv.cpu).base) (scalarAt inv.cpu)
    (pointAt s.mem (destination inv.cpu).base)
  reduced : Reduced s.mem (destination inv.cpu).base
  pc : s.pc = inv.cpu.reg 1
  sp : s.reg 2 = inv.cpu.reg 2
  saved : ∀ slot ∈ frameSlots, s.reg slot.register = inv.cpu.reg slot.register
  platform : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → s.reg r = inv.cpu.reg r
  frame : ∀ p, ¬(stack inv.cpu).Contains p → ¬(destination inv.cpu).Contains p →
    s.mem.cells p = inv.cpu.mem.cells p

theorem publish_copy {base : Addr} {inv : Invocation base} {s : CPU} (last : RoundState inv s 0) :
    Crypto.X25519.Invert.RISCV64.CopyResult s (publishedAt s) 2 9 0 0 12 := by
  apply copy_prefix s 2 9 0 0 2 4 12 (by decide) (by decide)
  intro i hi j
  rw [last.stack, last.output, BitVec.add_zero]
  apply caller_outside_delta _ inv.destinationValid
  intro p
  apply inv.stackOutput _ ⟨?_, p⟩
  rw [frame_base, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ (stack_valid inv) _ (by
    change 592 + (0 + 8 * i + j.val) < 992
    have := j.isLt
    omega)

theorem publish_frame {base : Addr} {inv : Invocation base} {s : CPU} (last : RoundState inv s 0)
    (p : Addr) (away : ¬(destination inv.cpu).Contains p) : (publishedAt s).mem.cells p = s.mem.cells p := by
  rw [(publish_copy last).memory, last.output, BitVec.add_zero]
  exact writeWords_outside _ _ _ _ _ (caller_outside_delta _ inv.destinationValid _ away)

theorem published_sp {base : Addr} {inv : Invocation base} {s : CPU} (last : RoundState inv s 0) :
    (publishedAt s).reg 2 = coreSP inv.cpu :=
  ((publish_copy last).regs _ (by decide)).trans last.stack

theorem published_pc {base : Addr} {inv : Invocation base} {s : CPU} (last : RoundState inv s 0) :
    (publishedAt s).pc = base + 0x13c#64 := by
  unfold publishedAt publish
  rw [copy_pc _ _ _ _ _ _ _ _ (by decide), last.pc, roundPC, if_pos rfl, BitVec.add_assoc]
  rfl

private theorem exit_path {base : Addr} {inv : Invocation base} {s : CPU} (last : RoundState inv s 0) :
    Replay (familyAt base) s (exitEvents s) (returnedAt s) := by
  have read : Readable s.mem (stack inv.cpu) :=
    ⟨inv.stackRead.extent, inv.stackRead.aligned, last.memory.stackRead⟩
  have data := copy_data s 2 9 0 0 2 4 12 (by decide) (by decide) (by
    intro i hi
    rw [last.stack, frame_base, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact read.window _ (by omega) (by change 592 + (0 + 8 * i) + 8 ≤ 992; omega))
    (by intro i hi; rw [last.output]; exact last.outputWrite.window _ (by omega) (by change 0 + 8 * i + 8 ≤ 96; omega))
  have copying : Replay (familyAt base) s (observations publish s) (publishedAt s) :=
    fragment_replay publish_decodes last.pc last.memory.loaded (last.memory.code_grants .wrapper) data
  have reads := restore_grants (publishedAt s) (by
    intro i hi
    rw [published_sp last, frame_base, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact copying.keeps_access _ (read.window _ (by omega) (by change 592 + (288 + 8 * i) + 8 ≤ 992; omega)))
  have codeRights : Crypto.Poly1305.RISCV64.CodeGrants ((familyAt base).bytes .wrapper) base (publishedAt s) := by
    have code := last.memory.code_grants .wrapper
    refine ⟨code.1, ?_⟩
    have keep := Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm copying.keeps_permissions (·.x)
    exact (keep _ _).trans code.2
  have unwindRun := fragment_replay unwind_decodes (published_pc last) (copying.keeps_code last.memory.loaded) codeRights reads
  exact copying.append unwindRun

private theorem restore_platform (s : CPU) (r : Reg) (known : r = 3#5 ∨ r = 4#5) :
    (execute unwind s).reg r = s.reg r := by
  have loop (ops : List Crypto.X25519.Invert.RISCV64.Op) (t : CPU)
      (clean : ∀ op ∈ ops, op.registerTarget ≠ some r) : (execute ops t).reg r = t.reg r := by
    induction ops generalizing t with
    | nil => rfl
    | cons op tail ih =>
      exact (ih (op.step t) (fun k h => clean k (List.mem_cons_of_mem _ h))).trans
        (op.keeps_register t r (clean op List.mem_cons_self))
  apply loop
  rcases known with rfl | rfl <;> decide +kernel

private theorem exit_regs {base : Addr} {inv : Invocation base} {s : CPU} (last : RoundState inv s 0) :
    (returnedAt s).reg 2 = inv.cpu.reg 2 ∧ (returnedAt s).pc = inv.cpu.reg 1 ∧
      (∀ slot ∈ frameSlots, (returnedAt s).reg slot.register = inv.cpu.reg slot.register) := by
  have index : ∀ slot ∈ frameSlots, slot.index < 13 ∧ frameSlot slot.index = slot := by decide +kernel
  have cells (p : Addr) (h : (spill inv.cpu).Contains p) :
      (publishedAt s).mem.cells p = (savedMemory inv.cpu).cells p :=
    (publish_frame last p (fun h' => inv.stackOutput p ⟨spill_inside inv p h, h'⟩)).trans (last.saved p h)
  have words (slot : FrameSlot) (hit : slot ∈ frameSlots) :
      (publishedAt s).mem.read64 ((publishedAt s).reg 2 + BitVec.ofNat 64 (288 + 8 * slot.index)) =
        inv.cpu.reg slot.register := by
    have addr : (publishedAt s).reg 2 + BitVec.ofNat 64 (288 + 8 * slot.index) =
        savedBase inv.cpu + BitVec.ofNat 64 (8 * slot.index) := by
      rw [published_sp last, savedBase, BitVec.ofNat_add, BitVec.add_assoc]
      rfl
    rw [addr]
    have read : (publishedAt s).mem.read64 (savedBase inv.cpu + BitVec.ofNat 64 (8 * slot.index)) =
        (savedMemory inv.cpu).read64 (savedBase inv.cpu + BitVec.ofNat 64 (8 * slot.index)) := by
      apply Secp256k1PointAffine.RISCV64.read64_agree
      intro i hi
      apply cells
      rw [saved_base, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ (spill_valid inv) _ (by
        change 8 * slot.index + i < 104
        have := (index slot hit).1
        omega)
    rw [read, savedMemory, writeWords_word _ _ _ 13 slot.index (index slot hit).1 (by decide), savedWords, (index slot hit).2]
  obtain ⟨sp, pc, regs⟩ := restores (publishedAt s) inv.cpu.reg words inv.returnAligned
  exact ⟨sp.trans (by rw [published_sp last, coreSP, BitVec.sub_add_cancel]), pc, regs⟩

set_option maxHeartbeats 1200000 in
theorem exit_replay {base : Addr} {inv : Invocation base} {s : CPU} (last : RoundState inv s 0) :
    Replay (familyAt base) s (exitEvents s) (returnedAt s) ∧ Returned inv (returnedAt s) := by
  have mem : (returnedAt s).mem = (publishedAt s).mem := restore_memory _
  have published : (publishedAt s).mem = writeWords s.mem (destination inv.cpu).base
      (fun i => s.mem.read64 ((localRegion inv.cpu .accumulator).base + BitVec.ofNat 64 (0 + 8 * i))) 12 := by
    rw [(publish_copy last).memory, last.output, last.stack, accumulator_base, BitVec.add_zero]
  have val (i : Nat) (h : i + 4 ≤ 12) :=
    copied_value (mem.trans published) i h
  have x := val 0 (by decide)
  have y := val 4 (by decide)
  have z := val 8 (by decide)
  change ValueAt (returnedAt s).mem ((destination inv.cpu).base + 0#64) =
    ValueAt s.mem ((localRegion inv.cpu .accumulator).base + 0#64) at x
  change ValueAt (returnedAt s).mem ((destination inv.cpu).base + 32#64) =
    ValueAt s.mem ((localRegion inv.cpu .accumulator).base + 32#64) at y
  change ValueAt (returnedAt s).mem ((destination inv.cpu).base + 64#64) =
    ValueAt s.mem ((localRegion inv.cpu .accumulator).base + 64#64) at z
  rw [BitVec.add_zero, BitVec.add_zero] at x
  have output : pointAt (returnedAt s).mem (destination inv.cpu).base = pointAt s.mem (localRegion inv.cpu .accumulator).base := by
    change montgomeryPoint (ValueAt (returnedAt s).mem (destination inv.cpu).base)
      (ValueAt (returnedAt s).mem ((destination inv.cpu).base + 32#64))
      (ValueAt (returnedAt s).mem ((destination inv.cpu).base + 64#64)) = _
    rw [x,y,z]
    rfl
  have result := last.accumulatorPoint
  simp only [pow_zero, Nat.div_one] at result
  obtain ⟨sp, pc, regs⟩ := exit_regs last
  refine ⟨exit_path last, ⟨?_, ?_, pc, sp, regs, ?_, ?_⟩⟩
  · rw [output]
    exact result
  · refine ⟨?_, ?_, ?_⟩
    · change ValueAt (returnedAt s).mem (destination inv.cpu).base < prime
      rw [x]
      exact last.accumulatorReduced.x
    · change ValueAt (returnedAt s).mem ((destination inv.cpu).base + 32#64) < prime
      rw [y]
      exact last.accumulatorReduced.y
    · change ValueAt (returnedAt s).mem ((destination inv.cpu).base + 64#64) < prime
      rw [z]
      exact last.accumulatorReduced.z
  · intro r known
    have other : r ≠ 5#5 := by rcases known with h | h <;> rw [h] <;> decide
    exact (restore_platform _ r known).trans (((publish_copy last).regs r other).trans (last.platform r known))
  · intro p noStack noDest
    rw [mem]
    exact (publish_frame last p noDest).trans (last.outer p noStack)

end Discv5.Imported.Secp256k1PointMul.RISCV64
