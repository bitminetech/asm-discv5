import ImportedProofs.Secp256k1LiftX.RISCV64.Publish

namespace Discv5.Imported.Secp256k1LiftX.RISCV64
set_option maxRecDepth 25000
set_option maxHeartbeats 9000000

open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (Op observations)
open Crypto.P256.ModPow.RISCV64 (Invocation cycle cycleTrace loopTrace enter examineBit skip latch productTrace)

theorem observations_length (ops : List Op) (s : CPU) : (observations ops s).length = ops.length := by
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

def powerSteps := enter.length + 256 * exponentCycleBound + Crypto.P256.ModPow.RISCV64.leave.length

theorem power_bound {base : Addr} (c : Invocation base) : c.trace.length ≤ powerSteps := by
  unfold powerSteps
  simp only [Invocation.trace, List.length_append, observations_length]
  have h := loop_bound 256 c.loopStart
  omega

theorem field_events_length (k : FieldSite) (s : CPU) :
    (k.call.fieldEvents k.op s).length = k.call.code.length + (nativeFieldCode k.op).length := by
  simp only [CallSite.fieldEvents, List.length_append, observations_length]

theorem start_events_length (s : CPU) : (startTrace s).length =
    enterCode.length + setup.length + tagCode.length + coordinateCode.length + WriteSite.input.code.length := by
  simp only [startTrace, frameTrace, List.length_append, observations_length, Nat.add_assoc]

theorem radicand_bound (s : CPU) : (radicandTrace s).length ≤ 1500 := by
  simp only [radicandTrace, List.length_append, field_events_length, start_events_length]
  decide +kernel

theorem candidate_bound {s : CPU} (r : PowerResources s (computedRadicand s)) :
    (candidateTrace s r).length ≤ powerSteps + 1506 := by
  simp only [candidateTrace, List.length_append, observations_length]
  have before := radicand_bound s
  have power := power_bound r.invocation
  have call : CallSite.candidate.code.length ≤ 6 := by decide +kernel
  omega

theorem square_bound {s : CPU} (r : PowerResources s (computedRadicand s)) (t : CPU) :
    (squareTrace r t).length ≤ powerSteps + 2006 := by
  simp only [squareTrace, List.length_append, observations_length, field_events_length]
  have before := candidate_bound r
  have localSteps : FieldSite.squareY.call.code.length + (nativeFieldCode FieldSite.squareY.op).length +
      squareCode.length ≤ 500 := by decide +kernel
  omega

theorem parity_bound (events : List (List Crypto.RISCV64.Access)) (s : CPU) :
    (parityTrace events s).length ≤ events.length + 500 := by
  simp only [parityTrace, List.length_append, field_events_length, observations_length]
  have part : WriteSite.one.code.length + FieldSite.decode.call.code.length +
      (nativeFieldCode FieldSite.decode.op).length + parityCode.length ≤ 500 := by decide +kernel
  omega

theorem sign_bound {events trace : List (List Crypto.RISCV64.Access)} {s : CPU}
    (shape : trace = parityTrace events s ∨
      trace = (parityTrace events s ++ observations WriteSite.zero.code (parityDecision s)) ++
        FieldSite.negate.call.fieldEvents FieldSite.negate.op (OperandSetup.zero.after (parityDecision s))) :
    trace.length ≤ (parityTrace events s).length + 80 := by
  rcases shape with rfl | rfl
  · omega
  · simp only [List.length_append, observations_length, field_events_length]
    have localSteps : WriteSite.zero.code.length + FieldSite.negate.call.code.length +
        (nativeFieldCode FieldSite.negate.op).length ≤ 80 := by decide +kernel
    omega

def stepBound : Nat := powerSteps + 2700

theorem bare_exit_bound (s : CPU) :
    (frameTrace s ++ observations leaveCode (tagged s)).length ≤ stepBound := by
  simp only [frameTrace, List.length_append, observations_length]
  decide +kernel

theorem coordinate_exit_bound (s : CPU) :
    ((frameTrace s ++ observations coordinateCode (tagged s)) ++ observations leaveCode (checked s)).length ≤
      stepBound := by
  simp only [frameTrace, List.length_append, observations_length]
  decide +kernel

theorem square_exit_bound {s : CPU} (r : PowerResources s (computedRadicand s)) (t : CPU) :
    (squareTrace r t ++ observations leaveCode (passedGate t)).length ≤ stepBound := by
  simp only [List.length_append, observations_length, stepBound]
  have square := square_bound r t
  have rest : leaveCode.length ≤ 20 := by decide +kernel
  omega

theorem publish_exit_bound {events : List (List Crypto.RISCV64.Access)} (t : CPU)
    (bound : events.length ≤ powerSteps + 2586) :
    ((events ++ observations WriteSite.result.code t) ++ observations leaveCode (published t)).length ≤ stepBound := by
  simp only [List.length_append, observations_length, stepBound]
  have rest : WriteSite.result.code.length + leaveCode.length ≤ 50 := by decide +kernel
  omega

end Discv5.Imported.Secp256k1LiftX.RISCV64
