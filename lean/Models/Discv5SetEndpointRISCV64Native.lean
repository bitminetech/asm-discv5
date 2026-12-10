import Models.Discv5SetEndpointRISCV64Replay

namespace Discv5.SetEndpoint.RISCV64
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


/-- A flattened sequence of actual fetched and retired Sail instructions. -/
inductive NativeRetires : Machine → Nat → Machine → Prop where
  | done (s : Machine) : NativeRetires s 0 s
  | next {s t u : Machine} {n : Nat} (step : NativeStep s t) (tail : NativeRetires t n u) :
      NativeRetires s (n+1) u

theorem NativeRetires.append {a b c : Machine} {m n : Nat}
    (left : NativeRetires a m b) (right : NativeRetires b n c) : NativeRetires a (m+n) c := by
  induction left with
  | done => simpa using right
  | next step tail ih =>
    have combined := NativeRetires.next step (ih right)
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using combined

theorem NativeRetires.prefix {s t u : Machine} {n m : Nat}
    (full : NativeRetires s n t) (candidate : NativeRetires s m u) (bounded : m ≤ n) :
    ∃ remaining, NativeRetires u remaining t ∧ m + remaining = n := by
  induction full generalizing m u with
  | done =>
    cases candidate with
    | done => exact ⟨0,.done _,rfl⟩
    | next _ _ => omega
  | next step rest ih =>
    cases candidate with
    | done => exact ⟨_,.next step rest,by simp⟩
    | next step' tail =>
      have same := step.deterministic step'
      cases same
      obtain ⟨remaining,continuation,count⟩ := ih tail (by omega)
      exact ⟨remaining,continuation,by omega⟩

/-- Native execution stops on first arrival at the external continuation. -/
inductive NativeRun (stop : Address) : Machine → Nat → Machine → Prop where
  | done (s : Machine) : NativeRun stop s 0 s
  | next {s t u : Machine} {n : Nat} (running : s.regs.get? .PC ≠ some stop)
      (step : NativeStep s t) (rest : NativeRun stop t n u) : NativeRun stop s (n+1) u

theorem NativeRun.append {stop : Address} {s t u : Machine} {n m : Nat}
    (a : NativeRun stop s n t) (b : NativeRun stop t m u) : NativeRun stop s (n+m) u := by
  induction a with
  | done => simpa using b
  | next away step tail ih => simpa [Nat.succ_add] using NativeRun.next away step (ih b)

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


end Discv5.SetEndpoint.RISCV64
