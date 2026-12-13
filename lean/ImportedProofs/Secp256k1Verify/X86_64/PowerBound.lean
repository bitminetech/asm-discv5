import Proofs.P256ModPow.X86Equal

namespace Crypto.P256.ModPow.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event ReportedAccess platformState savedReg)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.X25519.Mul.X86_64 (publicEvents)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open EthLib.Base.ByteOrder (toLE)

set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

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

private theorem site_bound (op : ProductSite) (s : Cpu) : (op.trace s).length = 5 + Crypto.P256.ModMul.X86_64.code.length := by
  have four : (prepare op.squares).length = 4 := by cases op <;> rfl
  simp only [ProductSite.trace, List.length_append, events_length, product_events_length, List.length_singleton, four]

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

theorem Invocation.verify_trace_bound {base : Val} (c : Invocation base) : c.trace.length ≤ stepBound := by
  change c.trace.length ≤ enter.length + 256 * cycleBound + leave.length
  simp only [trace, List.length_append, events_length]
  have steps := loop_bound 256 c.loopStart
  omega

end Crypto.P256.ModPow.X86_64
