import ImportedProofs.Secp256k1Verify.RISCV64.PrepareGrants
import ImportedProofs.Secp256k1Verify.RISCV64.HashStage

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64 (CPU Addr Memory)
open Crypto.HMACSHA256 (regionSlice_valid)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside writeWords_word)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.P256.ModAdd.RISCV64 (readLimbs writeLimbs wordAt)
open Crypto.P256.ModPow.RISCV64 (read_word_of_agreement run)
open Crypto.X25519.Invert.RISCV64 (scalar Op)

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

theorem Entry.copy_frame {s : CPU} (h : Entry s)
    (u : Memory) (dest n : Nat) (words : Nat → Addr) (fits : dest + 8*n ≤ 944)
    (p : Addr) (away : ¬ (pointSlot s dest (8*n)).Contains p) :
    (writeWords u (pointSlot s dest (8*n)).base words n).cells p = u.cells p := by
  have extent := regionSlice_valid (stack s) (992 + dest) (8*n) h.stackRead.extent
    (by change _ ≤ 1936; omega)
  have delta := caller_outside_delta _ extent p away
  exact writeWords_outside _ _ _ _ _ delta

theorem Entry.copied_local_word {s u : CPU} (h : Entry s)
    (m : Memory) (dest image n i : Nat) (fits : image + 8*n ≤ 0x1988)
    (index : i+4 ≤ n) (stable : ∀ p, (linked s).Contains p → m.cells p = s.mem.cells p)
    (memory : u.mem = writeWords m (pointSlot s dest (8*n)).base
      (fun j => m.read64 (s.pc + BitVec.ofNat 64 (image + 8*j))) n) :
    localWord s u (dest + 8 * i) = (readLimbs s.mem (s.pc + BitVec.ofNat 64 (image + 8 * i))).value := by
  have word (j : Nat) (bound : j < n) :
      u.mem.read64 ((pointSlot s dest (8*n)).base + BitVec.ofNat 64 (8*j)) =
        s.mem.read64 (s.pc + BitVec.ofNat 64 (image + 8 * j)) := by
    rw [memory, writeWords_word _ _ _ _ _ bound (by omega)]
    exact read_word_of_agreement s.mem m (linked s) h.imageRead.extent stable (image + 8 * j)
      (by change _ ≤ 0x1988; omega)
  have target (d : Nat) : (pointSlot s (dest + 8 * i) 32).base + BitVec.ofNat 64 (8*d) =
      (pointSlot s dest (8*n)).base + BitVec.ofNat 64 (8*(i+d)) := by
    simp only [point_slot_base, BitVec.ofNat_add, Nat.mul_add, BitVec.add_assoc]
  have src (d : Nat) : s.pc + BitVec.ofNat 64 (image + 8 * i) + BitVec.ofNat 64 (8*d) =
      s.pc + BitVec.ofNat 64 (image + 8 * (i + d)) := by
    simp only [BitVec.ofNat_add, Nat.mul_add, BitVec.add_assoc]
  have atWord (d : Nat) (small : d < 4) :
      u.mem.read64 ((pointSlot s (dest + 8 * i) 32).base + BitVec.ofNat 64 (8*d)) =
        s.mem.read64 (s.pc + BitVec.ofNat 64 (image + 8 * i) + BitVec.ofNat 64 (8*d)) := by
    rw [target, src]
    exact word (i+d) (by omega)
  have d0 := atWord 0 (by decide)
  norm_num only at d0
  simp only [BitVec.add_zero] at d0
  unfold localWord readLimbs
  rw [d0, atWord 1 (by decide), atWord 2 (by decide), atWord 3 (by decide)]

set_option linter.unusedSimpArgs false in
theorem initialize_memory (u : CPU) :
    let v := run initializeScalarOne u
    v.pc = u.pc + 18#64 ∧
      (∀ r : Crypto.RISCV64.Reg, r ≠ 5#5 → v.reg r = u.reg r) ∧
      v.mem = writeLimbs u.mem (u.reg 2 + 768#64) ⟨1#64,0#64,0#64,0#64⟩ := by
  have zero : u.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero u
  constructor
  · simp only [initializeScalarOne, run, scalar, Op.step, List.foldl_cons, List.foldl_nil,
      Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      CPU.pc, CPU.advance, CPU.put, CPU.write, BitVec.add_assoc]
    rfl
  constructor
  · intro r away
    by_cases rz : r = 0#5
    · subst r; exact (Crypto.RISCV64.reg_zero _).trans zero.symm
    simp [initializeScalarOne, run, scalar, Op.step,
      Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      Crypto.RISCV64.reg_advance, Crypto.RISCV64.memory_advance, Crypto.RISCV64.pc_advance, Crypto.RISCV64.reg_put, away, rz]
  · simp [initializeScalarOne, run, scalar, Op.step,
      Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      Crypto.RISCV64.reg_advance, Crypto.RISCV64.memory_advance, Crypto.RISCV64.pc_advance, Crypto.RISCV64.reg_put,
      Crypto.RISCV64.Width.store, writeLimbs, writeWords, wordAt, BitVec.add_assoc, zero]

end Discv5.Imported.Secp256k1Verify.RISCV64
