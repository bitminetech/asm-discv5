import ImportedProofs.Secp256k1PointAffine.X86_64.Equal
import Proofs.P256ModPow.X86Equal

namespace Discv5.Imported.Secp256k1PointAffine.X86_64.Bounds

open X86
open Crypto.Baseline (Authority)
open Crypto.P256.ModPow.X86_64
open Crypto.X25519.Mul.X86_64 (publicEvents)

private theorem events_length (ops : List Instr) (s : Cpu) : (publicEvents ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons i rest ih => simp only [publicEvents, List.length_cons, ih]

private theorem product_events_length (ops : List Instr) (s : Cpu) :
    (Crypto.P256.ModMul.X86_64.observe ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons i rest ih => simp only [Crypto.P256.ModMul.X86_64.observe, Crypto.Kzg.FrMul.X86_64.observe, List.length_cons, ih]

private def cycleBound := 2 * (5 + Crypto.P256.ModMul.X86_64.code.length) + examineBit.length + latch.length

private theorem site_bound (op : Crypto.P256.ModPow.X86_64.ProductSite) (s : Cpu) : (op.trace s).length = 5 + Crypto.P256.ModMul.X86_64.code.length := by
  have four : (prepare op.squares).length = 4 := by cases op <;> rfl
  simp only [Crypto.P256.ModPow.X86_64.ProductSite.trace, List.length_append, events_length, product_events_length, List.length_singleton, four]

private theorem cycle_bound (s : Cpu) : (cycleTrace s).length ≤ cycleBound := by
  unfold cycleTrace productTrace cycleBound
  simp only [List.length_append, site_bound, events_length]
  split
  · simp only [site_bound]
    omega
  · simp only [List.length_nil]
    omega

attribute [local irreducible] cycleTrace cycle in
private theorem loop_bound (n : Nat) (s : Cpu) : (loopTrace n s).length ≤ n * cycleBound := by
  induction n generalizing s with
  | zero => simp [loopTrace]
  | succ n ih =>
    simp only [loopTrace, List.length_append, Nat.succ_mul]
    have front := cycle_bound s
    have tail := ih (cycle s)
    omega

set_option maxRecDepth 16000 in

private theorem bound_def : stepBound = enter.length + 256 * cycleBound + Crypto.P256.ModPow.X86_64.leave.length := rfl

private theorem power_bound {base : Val} (c : Invocation base) : c.trace.length ≤ stepBound := by
  simp only [Invocation.trace, bound_def, List.length_append, events_length]
  have steps := loop_bound 256 c.loopStart
  omega

private theorem product_count (site : Discv5.Imported.Secp256k1PointAffine.X86_64.ProductSite) (s : Cpu) :
    (site.trace s).length = 5 + Crypto.P256.ModMul.X86_64.code.length := by
  have four : site.prepare.length = 4 := by cases site <;> rfl
  simp only [Discv5.Imported.Secp256k1PointAffine.X86_64.ProductSite.trace,
    List.length_append, events_length, product_events_length, List.length_singleton, four]

def maxSteps : Nat :=
  Discv5.Imported.Secp256k1PointAffine.X86_64.entry.length + 1 +
    Crypto.P256.ModPow.X86_64.stepBound +
    4 * (5 + Crypto.P256.ModMul.X86_64.code.length) +
    Discv5.Imported.Secp256k1PointAffine.X86_64.leave.length

theorem trace_bound {s : Cpu} {a : Authority} (h : WrapperEntry s a) :
    (nativeTrace h).length ≤ maxSteps := by
  unfold nativeTrace
  rw [trace_parts]
  simp only [WrapperEntry.power_run, prefixTrace, List.length_append, events_length,
    List.length_singleton, product_count]
  have power := power_bound ((h.restrict.power_admission (restricted_scoped (scope s) a)).invocation)
  unfold maxSteps
  omega

end Discv5.Imported.Secp256k1PointAffine.X86_64.Bounds
