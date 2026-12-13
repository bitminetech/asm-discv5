import ImportedProofs.Secp256k1Decompress.RISCV64.Replay
import Proofs.ARM64.ImportedPaddingFinish
import Proofs.HMACSHA256.ARM64Memory

namespace Discv5.Imported.Secp256k1Decompress.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Memory reg_put)
open Crypto.P256.ModPow.RISCV64 (run)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.RISCV64.Linked (checkFragment)

def loadWords (off : Nat) : List Op :=
  (List.range 4).map fun i =>
    scalar (.load .double (BitVec.ofNat 5 (14 + i)) 2 (BitVec.ofNat 64 (off + 8 * i))) 2

def writeByte (src : Reg) (off i : Nat) : List Op :=
  [scalar (.srli 31 src (BitVec.ofNat 6 (8 * (7 - i)))) 4,
   scalar (.store .byte 31 18 (BitVec.ofNat 64 (off + i))) 4]

def writeWord (src : Reg) (off : Nat) : List Op := (List.range 8).flatMap (writeByte src off)

def publishCoordinate (src dst : Nat) : List Op :=
  loadWords src ++ writeWord 17 dst ++ writeWord 16 (dst + 8) ++
    writeWord 15 (dst + 16) ++ writeWord 14 (dst + 24)

def publish : List Op :=
  publishCoordinate 96 0 ++ publishCoordinate 128 32 ++ [scalar (.addi 10 0 0) 2]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem publication_layout (base : Addr) : checkFragment (images base) .decompress 0x34 publish = true := by
  change checkFragment (images 0) .decompress 0x34 publish = true
  decide +kernel

private theorem reverse_byte (w : Addr) (i : Fin 8) :
    (w >>> (BitVec.ofNat 6 (8 * (7 - i.val))).toNat).setWidth 8 =
      (Arm64.rev64 w).extractLsb' (8 * i.val) 8 := by
  rw [Crypto.ARM64.Imported.rev64_byte, BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]

theorem store_byte (s : CPU) (src : Reg) (off i : Nat) :
    let out := run (writeByte src off i) s
    out.mem = s.mem.write8 (s.reg 18#5 + BitVec.ofNat 64 (off + i))
      ((s.reg src >>> (BitVec.ofNat 6 (8 * (7 - i))).toNat).setWidth 8) ∧
    out.pc = s.pc + 8#64 ∧ (∀ r : Reg, r ≠ 31#5 → out.reg r = s.reg r) := by
  let shifted := s.reg src >>> (BitVec.ofNat 6 (8 * (7 - i))).toNat
  let next := (s.advance 4).put 31#5 shifted
  have shape : run (writeByte src off i) s =
      (next.advance 4).write (s.mem.write8 (next.reg 18#5 + BitVec.ofNat 64 (off + i))
        ((next.reg 31#5).setWidth 8)) := rfl
  dsimp only
  rw [shape]
  refine ⟨?_, ?_, ?_⟩
  · simp (config := {decide := true}) [next, shifted, reg_put]
  · simp [next, BitVec.add_assoc]
  · intro r keep
    by_cases zero : r = 0#5
    · subst r
      exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero s).symm
    · simp [next, reg_put, zero, keep]

private def writes (m : Memory) (dst value : Addr) : Nat → Memory
  | 0 => m
  | i + 1 => (writes m dst value i).write8 (dst + BitVec.ofNat 64 i) (value.extractLsb' (8 * i) 8)

private theorem run_append (a b : List Op) (s : CPU) : run (a ++ b) s = run b (run a s) := by
  simp only [run, List.foldl_append]

attribute [local irreducible] run

private theorem write_prefix (s : CPU) (src : Reg) (other : src ≠ 31#5) (off n : Nat) (count : n ≤ 8) :
    let out := run ((List.range n).flatMap (writeByte src off)) s
    out.mem = writes s.mem (s.reg 18#5 + BitVec.ofNat 64 off) (Arm64.rev64 (s.reg src)) n ∧
    out.pc = s.pc + BitVec.ofNat 64 (8 * n) ∧ (∀ r : Reg, r ≠ 31#5 → out.reg r = s.reg r) := by
  induction n with
  | zero =>
    have nil (t : CPU) : run [] t = t := by simp only [run, List.foldl_nil]
    simp [List.range_zero, List.flatMap_nil, nil, writes]
  | succ n ih =>
    let prev := run ((List.range n).flatMap (writeByte src off)) s
    obtain ⟨mem, pc, regs⟩ := ih (by omega)
    obtain ⟨stored, after, final⟩ := store_byte prev src off n
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, run_append]
    refine ⟨?_, ?_, fun r away => (final r away).trans (regs r away)⟩
    · change (run (writeByte src off n) prev).mem = _
      rw [stored, show prev.mem = _ from mem, regs 18#5 (by decide), regs src other, writes,
        BitVec.ofNat_add, BitVec.add_assoc]
      have byte := reverse_byte (s.reg src) ⟨n, by omega⟩
      rw [show (s.reg src >>> (BitVec.ofNat 6 (8 * (7 - n))).toNat).setWidth 8 = _ from byte]
    · rw [after, show prev.pc = _ from pc, BitVec.add_assoc, Nat.mul_succ, BitVec.ofNat_add]

theorem write_word_effect (s : CPU) (src : Reg) (other : src ≠ 31#5) (off : Nat) :
    let out := run (writeWord src off) s
    out.mem = s.mem.write64 (s.reg 18#5 + BitVec.ofNat 64 off) (Arm64.rev64 (s.reg src)) ∧
    out.pc = s.pc + 64#64 ∧ (∀ r : Reg, r ≠ 31#5 → out.reg r = s.reg r) := by
  have bytes (m : Memory) (a w : Addr) : writes m a w 8 = m.write64 a w := rfl
  simpa only [writeWord, bytes] using write_prefix s src other off 8 (by decide)

private def loadedCoordinate (s : CPU) (off : Nat) : CPU := run (loadWords off) s

structure CoordinateRegisters (s out : CPU) (off : Nat) : Prop where
  memory : out.mem = s.mem
  pc : out.pc = s.pc + 8#64
  stack : out.reg 2 = s.reg 2
  output : out.reg 18 = s.reg 18
  high : out.reg 17 = s.mem.read64 (s.reg 2 + BitVec.ofNat 64 (off + 24))
  midHigh : out.reg 16 = s.mem.read64 (s.reg 2 + BitVec.ofNat 64 (off + 16))
  midLow : out.reg 15 = s.mem.read64 (s.reg 2 + BitVec.ofNat 64 (off + 8))
  low : out.reg 14 = s.mem.read64 (s.reg 2 + BitVec.ofNat 64 off)

set_option linter.unusedSimpArgs false in
theorem load_words_effect (s : CPU) (off : Nat) :
    CoordinateRegisters s (loadedCoordinate s off) off := by
  have indices : List.range 4 = [0, 1, 2, 3] := rfl
  constructor <;> simp (config := {decide := true}) [indices, loadedCoordinate, loadWords, run, Op.step,
    scalar, Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance,
    Crypto.RISCV64.pc_put, Crypto.RISCV64.Width.load, BitVec.add_assoc]

open Crypto.HMACSHA256.ARM64 (writeWords)

def serializedWords (s : CPU) (off : Nat) (i : Nat) : Addr :=
  Arm64.rev64 (s.mem.read64 (s.reg 2 + BitVec.ofNat 64 (off + 8 * (3 - i))))

def serializedMemory (s : CPU) (src dst : Nat) : Memory :=
  writeWords s.mem (s.reg 18 + BitVec.ofNat 64 dst) (serializedWords s src) 4

structure PublishedCoordinate (s out : CPU) (src dst : Nat) : Prop where
  pc : out.pc = s.pc + 264#64
  memory : out.mem = serializedMemory s src dst
  stack : out.reg 2 = s.reg 2
  output : out.reg 18 = s.reg 18

set_option maxHeartbeats 4000000 in
theorem publish_coordinate (s : CPU) (src dst : Nat) :
    PublishedCoordinate s (run (publishCoordinate src dst) s) src dst := by
  let t := loadedCoordinate s src
  let a := run (writeWord 17 dst) t
  let b := run (writeWord 16 (dst + 8)) a
  let c := run (writeWord 15 (dst + 16)) b
  let d := run (writeWord 14 (dst + 24)) c
  have load := load_words_effect s src
  obtain ⟨memA, pcA, regA⟩ := write_word_effect t 17 (by decide) dst
  obtain ⟨memB, pcB, regB⟩ := write_word_effect a 16 (by decide) (dst + 8)
  obtain ⟨memC, pcC, regC⟩ := write_word_effect b 15 (by decide) (dst + 16)
  obtain ⟨memD, pcD, regD⟩ := write_word_effect c 14 (by decide) (dst + 24)
  have coded : run (publishCoordinate src dst) s = d := by
    simp only [publishCoordinate, run_append, a, b, c, d]
    rfl
  rw [coded]
  constructor
  · change d.pc = _
    rw [show d.pc = _ from pcD, show c.pc = _ from pcC, show b.pc = _ from pcB, show a.pc = _ from pcA,
      show t.pc = _ from load.pc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · change d.mem = _
    rw [show d.mem = _ from memD, show c.mem = _ from memC, show b.mem = _ from memB,
      show a.mem = _ from memA, show t.mem = _ from load.memory]
    have outputA : a.reg 18#5 = s.reg 18#5 := (regA 18 (by decide)).trans load.output
    have outputB : b.reg 18#5 = s.reg 18#5 := (regB 18 (by decide)).trans outputA
    have outputC : c.reg 18#5 = s.reg 18#5 := (regC 18 (by decide)).trans outputB
    rw [outputC, outputB, outputA, show t.reg 18#5 = _ from load.output]
    rw [show c.reg 14 = _ from regC 14 (by decide), show b.reg 14 = _ from regB 14 (by decide),
      show a.reg 14 = _ from regA 14 (by decide), show t.reg 14 = _ from load.low]
    rw [show b.reg 15 = _ from regB 15 (by decide), show a.reg 15 = _ from regA 15 (by decide),
      show t.reg 15 = _ from load.midLow, show a.reg 16 = _ from regA 16 (by decide),
      show t.reg 16 = _ from load.midHigh, show t.reg 17 = _ from load.high]
    simp only [serializedMemory, serializedWords, writeWords, BitVec.ofNat_add, BitVec.add_assoc,
      Nat.reduceSub, Nat.reduceMul, Nat.add_zero, BitVec.add_zero]
    rfl
  · exact (regD 2 (by decide)).trans ((regC 2 (by decide)).trans
      ((regB 2 (by decide)).trans ((regA 2 (by decide)).trans load.stack)))
  · exact (regD 18 (by decide)).trans ((regC 18 (by decide)).trans
      ((regB 18 (by decide)).trans ((regA 18 (by decide)).trans load.output)))

end Discv5.Imported.Secp256k1Decompress.RISCV64
