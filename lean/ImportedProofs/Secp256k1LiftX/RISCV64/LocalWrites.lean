import ImportedProofs.Secp256k1LiftX.RISCV64.Square
import Proofs.P256PointLoad.RISCVFieldEffect
import Proofs.P256ModPow.RISCVCopies

namespace Discv5.Imported.Secp256k1LiftX.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.RISCV64.Linked (checkFragment)
open Crypto.P256.ModPow.RISCV64 (run store load)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.RISCV64 (readLimbs writeLimbs)
open Crypto.P256.PointLoad.RISCV64 (comparisonWords)

inductive WriteSite where
  | input | one | zero | result
  deriving DecidableEq

def WriteSite.offset : WriteSite → Nat
  | .input => 0x1aa
  | .one => 0x236
  | .zero => 0x25a
  | .result => 0x26e

def WriteSite.code : WriteSite → List Op
  | .input => [store 14 2 0 2, store 15 2 8 2, store 16 2 16 2, store 17 2 24 2]
  | .one => [scalar (.addi 5 0 1) 2, store 5 2 128 2,
      store 0 2 136 2, store 0 2 144 2, store 0 2 152 2]
  | .zero => [store 0 2 160 2, store 0 2 168 2, store 0 2 176 2, store 0 2 184 2]
  | .result => [
      load 5 2 64 2, store 5 9 32 4, load 5 2 72 2, store 5 9 40 4,
      load 5 2 80 2, store 5 9 48 4, load 5 2 88 2, store 5 9 56 4,
      load 5 27 40 4, store 5 9 64 4, load 5 27 48 4, store 5 9 72 4,
      load 5 27 56 4, store 5 9 80 4, load 5 27 64 4, store 5 9 88 4,
      scalar (.addi 10 0 0) 2]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem WriteSite.code_checked (site : WriteSite) (base : Addr) :
    checkFragment (images base) .lift site.offset site.code = true := by
  have address_independent (offset : Nat) (ops : List Op) :
      checkFragment (images base) .lift offset ops =
        checkFragment (images 0) .lift offset ops := by
    induction ops generalizing offset with
    | nil => rfl
    | cons op tail ih =>
      rw [checkFragment, checkFragment, ih]
      rfl
  rw [address_independent]
  cases site <;> decide +kernel

def WriteSite.next : WriteSite → Addr
  | .input | .zero => 8
  | .one => 10
  | .result => 58

def WriteSite.writes (site : WriteSite) (s : CPU) : Crypto.RISCV64.Memory :=
  match site with
  | .input => writeLimbs s.mem (s.reg 2) (comparisonWords s)
  | .one => writeLimbs s.mem (s.reg 2 + 128#64) ⟨1, 0, 0, 0⟩
  | .zero => writeLimbs s.mem (s.reg 2 + 160#64) ⟨0, 0, 0, 0⟩
  | .result => writeLimbs (writeLimbs s.mem (s.reg 9 + 32#64)
      (readLimbs s.mem (s.reg 2 + 64#64))) (s.reg 9 + 64#64)
      (readLimbs s.mem (s.reg 27 + 40#64))

structure LocalWrites (site : WriteSite) (s t : CPU) : Prop where
  stack : t.reg 2 = s.reg 2
  output : t.reg 9 = s.reg 9
  modulus : t.reg 27 = s.reg 27
  parity : t.reg 19 = s.reg 19
  pc : t.pc = s.pc + site.next
  status : t.reg 10 = if site = .result then 0 else s.reg 10

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
set_option linter.unusedSimpArgs false in
theorem WriteSite.register_effect (site : WriteSite) (s : CPU) :
    LocalWrites site s (run site.code s) := by
  have zero : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  cases site <;> constructor <;> simp (config := {decide := true}) [WriteSite.code,
    WriteSite.next, run, scalar, store, load, Op.step, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put,
    Crypto.RISCV64.reg_advance, Crypto.RISCV64.pc_put, BitVec.add_assoc, zero]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
set_option linter.unusedSimpArgs false in
theorem WriteSite.workspace_effect (site : WriteSite) (s : CPU) (localWrite : site ≠ .result) :
    (run site.code s).mem = site.writes s := by
  have zero : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  cases site <;> simp (config := {decide := true}) [WriteSite.code, WriteSite.writes, run, scalar,
    store, Op.step, Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance,
    Crypto.RISCV64.pc_put, Crypto.RISCV64.Width.store, comparisonWords, writeLimbs,
    Crypto.HMACSHA256.ARM64.writeWords, Crypto.P256.ModAdd.RISCV64.wordAt,
    BitVec.add_assoc, BitVec.reduceAdd, zero] at localWrite ⊢

open Crypto.X25519.Invert.RISCV64 (copyPrefix copy_prefix)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside read64_eq_of_cells)
open Crypto.P256.ModPow.RISCV64 (word_writes_congr)
open Crypto.P256.ModAdd.RISCV64 (wordAt)

structure PublishSeparation (s : CPU) : Prop where
  y : ∀ i < 4, ∀ j : Fin 8, 32 ≤
    (s.reg 2 + BitVec.ofNat 64 (64 + 8 * i) + BitVec.ofNat 64 j.val - (s.reg 9 + 32#64)).toNat
  zFromY : ∀ i < 4, ∀ j : Fin 8, 32 ≤
    (s.reg 27 + BitVec.ofNat 64 (40 + 8 * i) + BitVec.ofNat 64 j.val - (s.reg 9 + 32#64)).toNat
  zFromZ : ∀ i < 4, ∀ j : Fin 8, 32 ≤
    (s.reg 27 + BitVec.ofNat 64 (40 + 8 * i) + BitVec.ofNat 64 j.val - (s.reg 9 + 64#64)).toNat

private theorem read_word (s : CPU) (r : Reg) (off : Addr) (i : Nat) (hi : i < 4) :
    wordAt (readLimbs s.mem (s.reg r + off)) i = s.mem.read64 (s.reg r + off + BitVec.ofNat 64 (8 * i)) := by
  interval_cases i <;> simp [readLimbs, wordAt]

private theorem publish_code : WriteSite.result.code =
    copyPrefix 2 9 64 32 2 4 4 ++ copyPrefix 27 9 40 64 4 4 4 ++ [scalar (.addi 10 0 0) 2] := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 7500000 in
theorem publish_effect (s : CPU) (apart : PublishSeparation s) :
    (run WriteSite.result.code s).mem = WriteSite.result.writes s := by
  let first := run (copyPrefix 2 9 64 32 2 4 4) s
  let second := run (copyPrefix 27 9 40 64 4 4 4) first
  have y := copy_prefix s 2 9 64 32 2 4 4 (by decide) (by decide) apart.y
  have keep (r : Reg) (different : r ≠ 5#5) : first.reg r = s.reg r := y.regs r different
  have yMem : first.mem = writeLimbs s.mem (s.reg 9 + 32#64) (readLimbs s.mem (s.reg 2 + 64#64)) := by
    rw [show first.mem = _ from y.memory, writeLimbs]
    apply word_writes_congr
    intro i hi
    rw [read_word _ _ _ _ hi, BitVec.ofNat_add, BitVec.add_assoc]
  have separate (i : Nat) (hi : i < 4) (j : Fin 8) :
      32 ≤ (first.reg 27 + BitVec.ofNat 64 (40 + 8 * i) + BitVec.ofNat 64 j.val -
        (first.reg 9 + 64#64)).toNat := by
    rw [keep 27 (by decide), keep 9 (by decide)]
    exact apart.zFromZ i hi j
  have z := copy_prefix first 27 9 40 64 4 4 4 (by decide) (by decide) separate
  have zMem : second.mem = WriteSite.result.writes s := by
    rw [show second.mem = _ from z.memory, keep 27 (by decide), keep 9 (by decide),
      WriteSite.writes, ← yMem, writeLimbs]
    apply word_writes_congr
    intro i hi
    rw [read_word _ _ _ _ hi, BitVec.ofNat_add, ← BitVec.add_assoc]
    change first.mem.read64 _ = s.mem.read64 _
    rw [yMem, writeLimbs]
    apply read64_eq_of_cells
    intro j
    apply writeWords_outside
    simpa only [BitVec.ofNat_add, BitVec.add_assoc] using apart.zFromY i hi j
  rw [publish_code]
  have whole : run (copyPrefix 2 9 64 32 2 4 4 ++ copyPrefix 27 9 40 64 4 4 4 ++
      [scalar (.addi 10 0 0) 2]) s = (scalar (.addi 10 0 0) 2).step second := by
    simp [run, List.foldl_append, first, second]
  rw [whole]
  exact zMem

end Discv5.Imported.Secp256k1LiftX.RISCV64
