import Proofs.P256ModPow.RISCVEqual

namespace Crypto.P256.ModPow.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.Linked (Scheduled)
open Crypto.RISCV64.SailPort
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (OwnedTiming PlacedSailTransfer within_scope frameSlot)
open Crypto.X25519.Invert.RISCV64 (Op observations)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open EthLib.Base.ByteOrder (toLE)

set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

private theorem observations_length (ops : List Op) (s : CPU) : (observations ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih => simp only [observations, List.length_cons, ih]

private theorem child_observations_length (ops : List Crypto.Poly1305.RISCV64.Op) (s : CPU) :
    (Crypto.Poly1305.RISCV64.observations ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih => simp only [Crypto.Poly1305.RISCV64.observations, List.length_cons, ih]

private def cycleBound := 2 * (5 + Crypto.P256.ModMul.RISCV64.program.length) + (examineBit ++ [skip]).length + latch.length

private theorem site_bound (site : ProductSite) (s : CPU) :
    (site.trace s).length = 5 + Crypto.P256.ModMul.RISCV64.program.length := by
  have top : (prepare site.isSquare ++ [site.instruction]).length = 5 := by cases site <;> rfl
  simp only [ProductSite.trace, List.length_append, observations_length, child_observations_length, top]

private theorem cycle_bound (s : CPU) : (cycleTrace s).length ≤ cycleBound := by
  unfold cycleTrace productTrace cycleBound
  simp only [List.length_append, site_bound, observations_length]
  split
  · simp only [site_bound]
    omega
  · simp only [List.length_nil]
    omega

attribute [local irreducible] cycle cycleTrace in
private theorem loop_bound (n : Nat) (s : CPU) : (loopTrace n s).length ≤ n * cycleBound := by
  induction n generalizing s with
  | zero => simp [loopTrace]
  | succ n ih =>
    simp only [loopTrace, List.length_append, Nat.succ_mul]
    have first := cycle_bound s
    have rest := ih (cycle s)
    omega

theorem Invocation.verify_trace_bound {base : Addr} (c : Invocation base) : c.trace.length ≤ stepBound := by
  change c.trace.length ≤ enter.length + 256 * cycleBound + leave.length
  simp only [trace, List.length_append, observations_length]
  have h := loop_bound 256 c.loopStart
  omega

end Crypto.P256.ModPow.RISCV64
