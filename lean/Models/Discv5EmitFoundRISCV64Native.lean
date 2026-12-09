import Models.Discv5EmitFoundRISCV64Replay

namespace Discv5.EmitFound.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Encoding link)

/-- One actual fetched, decoded and retired instruction from the unified
interpreter. Successful retirement carries no premise about the caller's
chosen proof sites or its eventual transcript. -/
inductive NativeStep : Machine → Machine → Prop where
  | step {s t : Machine} (encoding : Encoding) (instruction : LeanRV64D.instruction)
      (fetch : (LeanRV64D.Functions.fetch ()).run s = .ok encoding.fetchResult s)
      (decode : encoding.decode.run s = .ok instruction s)
      (retire : (retireDecoded encoding.width instruction).run s = .ok true t) : NativeStep s t

private theorem encoding_injective {a b : Encoding} (h : a.fetchResult = b.fetchResult) : a = b := by
  cases a <;> cases b <;> simp_all [Discv5.LogDistance.RISCV64.Encoding.fetchResult]

theorem NativeStep.deterministic {s a b : Machine} (left : NativeStep s a) (right : NativeStep s b) : a = b := by
  cases left with
  | step encoding instruction fetched decoded retired =>
    cases right with
    | step encoding' instruction' fetched' decoded' retired' =>
      have e : encoding = encoding' := encoding_injective (EStateM.Result.ok.inj (fetched.symm.trans fetched')).1
      subst encoding'
      have i : instruction = instruction' := (EStateM.Result.ok.inj (decoded.symm.trans decoded')).1
      subst instruction'
      exact (EStateM.Result.ok.inj (retired.symm.trans retired')).2

/-- Native execution stops on first arrival at the external continuation. -/
inductive NativeRun (stop : Address) : Machine → Nat → Machine → Prop where
  | done (s : Machine) : NativeRun stop s 0 s
  | next {s t u : Machine} {n : Nat} (running : s.regs.get? .PC ≠ some stop)
      (step : NativeStep s t) (rest : NativeRun stop t n u) : NativeRun stop s (n+1) u

theorem NativeRun.prefix_bound {stop : Address} {s t u : Machine} {n m : Nat}
    (full : NativeRun stop s n t) (candidate : NativeRun stop s m u)
    (finished : t.regs.get? .PC = some stop) : m ≤ n := by
  induction full generalizing m u with
  | done =>
    cases candidate with
    | done => exact Nat.le_refl _
    | next running _ _ => exact (running finished).elim
  | next running step rest ih =>
    cases candidate with
    | done => exact Nat.zero_le _
    | next _ step' tail =>
      have eq := step.deterministic step'
      cases eq
      exact Nat.succ_le_succ (ih tail finished)

theorem NativeRun.extension {stop : Address} {s t u : Machine} {n m : Nat}
    (full : NativeRun stop s n t) (candidate : NativeRun stop s m u)
    (finished : t.regs.get? .PC = some stop) :
    ∃ k, NativeRun stop u k t ∧ m + k = n := by
  induction full generalizing m u with
  | done =>
    cases candidate with
    | done => exact ⟨0, .done _, rfl⟩
    | next running _ _ => exact (running finished).elim
  | next running step rest ih =>
    cases candidate with
    | done => exact ⟨_, .next running step rest, by simp⟩
    | next _ step' tail =>
      have eq := step.deterministic step'
      cases eq
      obtain ⟨k, following, count⟩ := ih tail finished
      exact ⟨k, following, by omega⟩

/-- Every proper native prefix can retire the next fetched instruction. -/
theorem NativeRun.progress {stop : Address} {s t u : Machine} {n m : Nat}
    (full : NativeRun stop s n t) (candidate : NativeRun stop s m u)
    (finished : t.regs.get? .PC = some stop) (short : m < n) :
    ∃ v, NativeStep u v := by
  obtain ⟨k, remaining, count⟩ := full.extension candidate finished
  cases remaining with
  | done => omega
  | next _ step _ => exact ⟨_, step⟩

end Discv5.EmitFound.RISCV64
