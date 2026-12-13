import ImportedProofs.Secp256k1PointMul.RISCV64.Zero

namespace Discv5.Imported.Secp256k1PointMul.RISCV64

open Crypto.RISCV64 (CPU Addr Access reg_put reg_advance)
open Crypto.X25519.Invert.RISCV64 (Op execute DataGrants)

def limbAddress (s : CPU) (i : Fin 256) : Addr := s.reg 18 + BitVec.ofNat 64 (8 * (i.val / 64))

private def maskPrefix : List Op := maskCode.take 3
private def maskLoad : Op := scalarOp (.load .double 5 5 0) 4
private def maskRest : List Op := maskCode.drop 4

private theorem advance_put (s : CPU) (r : Crypto.RISCV64.Reg) (v : Addr) (n : Nat) :
    (s.put r v).advance n = (s.advance n).put r v := rfl

private theorem advance_sum (s : CPU) (m n : Nat) : (s.advance m).advance n = s.advance (m + n) := by
  simp [CPU.advance, BitVec.ofNat_add, BitVec.add_assoc]

private theorem put_same (s : CPU) (r : Crypto.RISCV64.Reg) (a b : Addr) :
    (s.put r a).put r b = s.put r b := by
  simp [CPU.put]

set_option linter.unusedSimpArgs false in
private theorem first_phase (s : CPU) (i : Fin 256) (counter : s.reg 19 = BitVec.ofNat 64 i.val) :
    execute maskPrefix s = (s.advance 8).put 5 (limbAddress s i) := by
  have offset := (by decide +kernel : ∀ k : Fin 256,
      (BitVec.ofNat 64 k.val >>> 6) <<< 3 = BitVec.ofNat 64 (8 * (k.val / 64))) i
  simp (config := {decide := true}) [maskPrefix, maskCode, execute, scalarOp,
    Crypto.X25519.Invert.RISCV64.scalar, Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, advance_put, advance_sum,
    reg_put, reg_advance, put_same, limbAddress]
  rw [show s.reg 19#5 = BitVec.ofNat 64 i.val from counter, offset, BitVec.add_comm]

private theorem load_phase (s : CPU) (i : Fin 256) (counter : s.reg 19 = BitVec.ofNat 64 i.val) :
    maskLoad.step (execute maskPrefix s) = (s.advance 12).put 5 (s.mem.read64 (limbAddress s i)) := by
  rw [first_phase s i counter]
  change (((s.advance 8).put 5 (limbAddress s i)).advance 4).put 5
    (s.mem.read64 (((s.advance 8).put 5 (limbAddress s i)).reg 5 + 0#64)) = _
  simp (config := {decide := true}) [advance_put, advance_sum, reg_put, put_same]

private theorem mask_bit (scalar : Nat) (i : Fin 256) :
    -(scalarLimb scalar (i.val / 64) >>> (i.val % 64) &&& 1#64) =
      if scalar.testBit i.val then -1#64 else 0#64 := by
  rw [BitVec.and_one_eq_setWidth_ofBool_getLsbD, BitVec.getLsbD_ushiftRight, Nat.add_zero,
    loaded_scalar_bit]
  cases scalar.testBit i.val <;> rfl

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 1000000 in
theorem mask_effect (s : CPU) (i : Fin 256) (scalar : Nat)
    (counter : s.reg 19 = BitVec.ofNat 64 i.val)
    (limb : s.mem.read64 (limbAddress s i) = scalarLimb scalar (i.val / 64)) :
    execute maskCode s =
      ((s.advance 26).put 5 (if scalar.testBit i.val then -1#64 else 0#64)).put 6 0 := by
  have splitCode : maskCode = (maskPrefix ++ [maskLoad]) ++ maskRest := rfl
  conv => lhs; rw [splitCode]; unfold execute; rw [List.foldl_append, List.foldl_append]
  change execute maskRest (maskLoad.step (execute maskPrefix s)) = _
  rw [load_phase s i counter, limb]
  have count : (s.reg 19#5).toNat % 64 = i.val % 64 := by
    rw [show s.reg 19#5 = BitVec.ofNat 64 i.val from counter, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := i.isLt; omega : i.val < 2^64)]
  simp (config := {decide := true}) [maskRest, maskCode, execute, scalarOp,
    Crypto.X25519.Invert.RISCV64.scalar, Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, advance_put, advance_sum,
    reg_put, reg_advance, Crypto.RISCV64.reg_zero, put_same, count, mask_bit]

theorem mask_grants (s : CPU) (i : Fin 256) (counter : s.reg 19 = BitVec.ofNat 64 i.val)
    (grant : (Access.read (limbAddress s i) .double).permitted s.mem = true) :
    DataGrants maskCode s := by
  refine ⟨rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, trivial⟩
  change (Access.read ((execute maskPrefix s).reg 5 + 0#64) .double).permitted
    (execute maskPrefix s).mem && true = true
  rw [first_phase s i counter]
  simpa (config := {decide := true}) [reg_put, reg_advance] using grant

private def maskEvents (pc limb : Addr) : List (List Access) :=
  [[.fetch pc 4], [.fetch (pc + 4#64) 2], [.fetch (pc + 6#64) 2],
   [.fetch (pc + 8#64) 4, .read limb .double], [.fetch (pc + 12#64) 4],
   [.fetch (pc + 16#64) 4], [.fetch (pc + 20#64) 4], [.fetch (pc + 24#64) 2]]

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 1000000 in
private theorem mask_trace (s : CPU) (i : Fin 256) (counter : s.reg 19 = BitVec.ofNat 64 i.val) :
    Crypto.X25519.Invert.RISCV64.observations maskCode s = maskEvents s.pc (limbAddress s i) := by
  rw [show maskCode = (maskPrefix ++ [maskLoad]) ++ maskRest from rfl,
    observations_append, observations_append]
  rw [show execute (maskPrefix ++ [maskLoad]) s = maskLoad.step (execute maskPrefix s) from List.foldl_append,
    load_phase s i counter, first_phase s i counter]
  simp (config := {decide := true}) [maskEvents, maskPrefix, maskCode, maskRest, maskLoad,
    Crypto.X25519.Invert.RISCV64.observations, scalarOp, Crypto.X25519.Invert.RISCV64.scalar,
    Op.step, Op.accesses, Op.width, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Instruction.observations, Crypto.RISCV64.Op.accesses,
    CPU.advance, Crypto.RISCV64.reg_put, BitVec.add_assoc]

theorem mask_public {s t : CPU} (i : Fin 256) (pc : s.pc = t.pc) (scalar : s.reg 18 = t.reg 18)
    (ixS : s.reg 19 = BitVec.ofNat 64 i.val) (ixT : t.reg 19 = BitVec.ofNat 64 i.val) :
    Crypto.X25519.Invert.RISCV64.observations maskCode s =
      Crypto.X25519.Invert.RISCV64.observations maskCode t := by
  rw [mask_trace s i ixS, mask_trace t i ixT]
  exact congrArg₂ maskEvents pc (congrArg (· + BitVec.ofNat 64 (8 * (i.val / 64))) scalar)

end Discv5.Imported.Secp256k1PointMul.RISCV64
