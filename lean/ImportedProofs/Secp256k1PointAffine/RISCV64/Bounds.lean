import ImportedProofs.Secp256k1PointAffine.RISCV64.Scheduled

namespace Discv5.Imported.Secp256k1PointAffine.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (Op observations)
open Crypto.P256.ModPow.RISCV64 (Invocation cycle cycleTrace loopTrace enter examineBit skip latch productTrace)

private theorem observations_length (ops : List Op) (s : CPU) : (observations ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons _ _ ih => simp only [observations, List.length_cons, ih]

private theorem core_observations_length (ops : List Crypto.Poly1305.RISCV64.Op) (s : CPU) :
    (Crypto.Poly1305.RISCV64.observations ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons _ _ ih => simp only [Crypto.Poly1305.RISCV64.observations, List.length_cons, ih]

private abbrev mulSteps := Crypto.P256.ModMul.RISCV64.program.length

private theorem round_product_length (site : Crypto.P256.ModPow.RISCV64.ProductSite) (s : CPU) :
    (site.trace s).length = 5 + mulSteps := by
  have h : (Crypto.P256.ModPow.RISCV64.prepare site.isSquare ++ [site.instruction]).length = 5 := by
    cases site <;> rfl
  simp only [Crypto.P256.ModPow.RISCV64.ProductSite.trace, List.length_append, observations_length,
    core_observations_length, h]

private def exponentCycleBound := 2 * (5 + mulSteps) + (examineBit ++ [skip]).length + latch.length

private theorem cycle_bound (s : CPU) : (cycleTrace s).length ≤ exponentCycleBound := by
  unfold cycleTrace productTrace exponentCycleBound
  simp only [List.length_append, round_product_length, observations_length]
  split
  · simp only [round_product_length]
    omega
  · simp only [List.length_nil]
    omega

attribute [local irreducible] cycle cycleTrace in
private theorem loop_bound (n : Nat) (s : CPU) : (loopTrace n s).length ≤ n * exponentCycleBound := by
  induction n generalizing s with
  | zero => simp [loopTrace]
  | succ n ih =>
    simp only [loopTrace, List.length_append, Nat.succ_mul]
    have first := cycle_bound s
    have rest := ih (cycle s)
    omega

private def powerSteps := enter.length + 256 * exponentCycleBound + Crypto.P256.ModPow.RISCV64.leave.length

private theorem power_bound {base : Addr} (c : Invocation base) :
    c.trace.length ≤ powerSteps := by
  unfold powerSteps
  simp only [Invocation.trace, List.length_append, observations_length]
  have h := loop_bound 256 c.loopStart
  omega

private theorem product_length (site : ProductSite) (s : CPU) : (site.trace s).length = 5 + mulSteps := by
  have top : site.ops.length = 5 := by cases site <;> rfl
  simp only [ProductSite.trace, List.length_append, observations_length, core_observations_length, top]

def stepBound : Nat :=
  (entry ++ [powerCall]).length + powerSteps + 4 * (5 + mulSteps) + leave.length

theorem Sequence.trace_bound {s : CPU} (states : Sequence s) (c : WrapperEntry s) :
    (states.trace c).length ≤ stepBound := by
  have power := power_bound (powerInvocation c)
  simp only [Sequence.trace, stepBound, List.length_append, observations_length, product_length]
  omega

end Discv5.Imported.Secp256k1PointAffine.RISCV64
