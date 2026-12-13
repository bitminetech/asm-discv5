import ImportedProofs.Secp256k1PointMul.RISCV64.ChildFront

namespace Discv5.Imported.Secp256k1PointMul.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.X25519.Invert.RISCV64 (Op execute observations DataGrants)
open Crypto.P256.ModPow.RISCV64 (store allowed_after)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.Baseline (Region)

private def zeros (off : Nat) : Nat → List Op
  | 0 => []
  | n + 1 => zeros off n ++ [store 0 2 (BitVec.ofNat 64 (off + 8 * n)) 2]

private theorem zero_shape (off : Nat) : zeroCode off = zeros off 4 := rfl

private theorem zero_step (off : Nat) (s : CPU) :
    (store 0 2 (BitVec.ofNat 64 off) 2).step s =
      (s.advance 2).write (s.mem.write64 (s.reg 2 + BitVec.ofNat 64 off) 0) := rfl

theorem execute_append (a b : List Op) (s : CPU) : execute (a ++ b) s = execute b (execute a s) :=
  List.foldl_append

theorem observations_append (a b : List Op) (s : CPU) :
    observations (a ++ b) s = observations a s ++ observations b (execute a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons op rest ih =>
    simp only [List.cons_append, observations, execute, List.foldl_cons, ih]

private theorem zeros_effect (s : CPU) (off n : Nat) :
    execute (zeros off n) s =
      { s.advance (2 * n) with mem := writeWords s.mem (s.reg 2 + BitVec.ofNat 64 off) (fun _ => 0) n } := by
  induction n with
  | zero => simp [zeros, execute, writeWords, CPU.advance]
  | succ n ih =>
    rw [zeros, execute_append]
    change (store 0 2 (BitVec.ofNat 64 (off + 8 * n)) 2).step (execute (zeros off n) s) = _
    rw [zero_step, ih]
    change CPU.mk (s.pc + BitVec.ofNat 64 (2 * n) + 2#64) s.regs
      ((writeWords s.mem (s.reg 2 + BitVec.ofNat 64 off) (fun _ => 0) n).write64
        (s.reg 2 + BitVec.ofNat 64 (off + 8 * n)) 0) =
      CPU.mk (s.pc + BitVec.ofNat 64 (2 * (n + 1))) s.regs
        (writeWords s.mem (s.reg 2 + BitVec.ofNat 64 off) (fun _ => 0) (n + 1))
    rw [Nat.mul_succ 2 n, BitVec.ofNat_add, ← BitVec.add_assoc, writeWords,
      BitVec.ofNat_add, ← BitVec.add_assoc]

theorem zero_effect (s : CPU) (off : Nat) :
    execute (zeroCode off) s =
      { s.advance 8 with mem := writeWords s.mem (s.reg 2 + BitVec.ofNat 64 off) (fun _ => 0) 4 } := by
  rw [zero_shape, zeros_effect]

theorem zero_value (m : Crypto.RISCV64.Memory) (p : Addr) :
    ValueAt (writeWords m p (fun _ => 0) 4) p = 0 := by
  have word (i : Nat) (hi : i < 4) := writeWords_word m p (fun _ => 0) 4 i hi (by decide)
  have low : (writeWords m p (fun _ => 0) 4).read64 p = 0 := by
    simpa only [Nat.mul_zero, BitVec.add_zero] using word 0 (by decide)
  unfold ValueAt Secp256k1PointDouble.RISCV64.ValueAt Crypto.P256.ModAdd.RISCV64.readLimbs
  rw [low, word 1 (by decide), word 2 (by decide), word 3 (by decide)]
  decide +kernel

theorem zero_grants (s : CPU) (off : Nat)
    (write : ∀ i < 4, (Access.write (s.reg 2 + BitVec.ofNat 64 (off + 8 * i)) .double).permitted s.mem = true) :
    DataGrants (zeroCode off) s := by
  rw [zero_shape]
  have generic (n : Nat) (bounds : n ≤ 4) : DataGrants (zeros off n) s := by
    induction n with
    | zero => trivial
    | succ n ih =>
      rw [zeros, Crypto.X25519.Invert.RISCV64.dataGrants_append]
      refine ⟨ih (by omega), ?_⟩
      let t := execute (zeros off n) s
      change ((Access.write (t.reg 2 + BitVec.ofNat 64 (off + 8 * n)) .double).permitted t.mem && true = true) ∧ True
      have shape := zeros_effect s off n
      have eqSP : t.reg 2 = s.reg 2 := by rw [show t = _ from shape]; rfl
      have eqMem : t.mem = _ := congrArg CPU.mem shape
      refine ⟨?_, trivial⟩
      rw [eqSP, eqMem]
      simp only [Access.permitted, Crypto.RISCV64.Width.bytes, Crypto.HMACSHA256.ARM64.writeWords_canWrite,
        decide_true, Bool.and_true]
      exact write n (by omega)
  exact generic 4 (by decide)

private theorem zeros_public {s t : CPU} (off n : Nat) (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2) :
    observations (zeros off n) s = observations (zeros off n) t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [zeros, observations_append, observations_append]
    apply congrArg₂ List.append ih
    rw [zeros_effect, zeros_effect]
    change [[Access.fetch (s.pc + BitVec.ofNat 64 (2 * n)) 2,
      Access.write (s.reg 2 + BitVec.ofNat 64 (off + 8 * n)) .double]] =
      [[Access.fetch (t.pc + BitVec.ofNat 64 (2 * n)) 2,
      Access.write (t.reg 2 + BitVec.ofNat 64 (off + 8 * n)) .double]]
    rw [pc, sp]

theorem zero_public {s t : CPU} (off : Nat) (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2) :
    observations (zeroCode off) s = observations (zeroCode off) t := by
  rw [zero_shape]
  exact zeros_public off 4 pc sp

end Discv5.Imported.Secp256k1PointMul.RISCV64
