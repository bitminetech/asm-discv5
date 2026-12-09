import Models.Discv5CandidateFindRISCV64Replay

namespace Discv5.IPFits.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Encoding link)

/-- Unified execution dispatch for every instruction in the caller and its
linked callees, including compressed branch-if-zero used by byte helpers. -/
def nativeExpand : instruction → Option ExecutionResult
  | .C_BEQZ (imm, reg) => some (execute_C_BEQZ imm reg)
  | .C_LUI (imm, dst) => some (execute_C_LUI imm dst)
  | .C_LD (off, src, dst) => some (execute_C_LD off src dst)
  | .C_SRLI (amount, dst) => some (execute_C_SRLI amount dst)
  | .C_XOR (dst, rhs) => some (execute_C_XOR dst rhs)
  | i => Discv5.CandidateFind.RISCV64.expand i

def nativeScalar : instruction → SailM ExecutionResult
  | .UTYPE (imm, dst, op) => execute_UTYPE imm dst op
  | i => Discv5.CandidateFind.RISCV64.executeScalar i

def nativeExecute (i : instruction) : SailM ExecutionResult :=
  match nativeExpand i with
  | some (.ExecuteAs scalar) => nativeScalar scalar
  | _ => nativeScalar i

def nativeRetireDecoded (width : Nat) (i : instruction) : SailM Bool := do
  let pc ← get_arch_pc ()
  set_next_pc (pc + BitVec.ofNat 64 width)
  match ← nativeExecute i with
  | .Retire_Success () =>
    tick_pc ()
    pure true
  | _ => pure false

/-- One actual fetched, decoded and retired instruction from the unified
interpreter. Successful retirement carries no premise about the caller's
chosen proof sites or its eventual transcript. -/
inductive NativeStep : Machine → Machine → Prop where
  | step {s t : Machine} (encoding : Encoding) (instruction : LeanRV64D.instruction)
      (fetch : (LeanRV64D.Functions.fetch ()).run s = .ok encoding.fetchResult s)
      (decode : encoding.decode.run s = .ok instruction s)
      (retire : (nativeRetireDecoded encoding.width instruction).run s = .ok true t) : NativeStep s t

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

/-- Native executions with the same start and retirement count have the same
state, including prefixes that have not reached the continuation. -/
theorem NativeRun.same_length {stop : Address} {s t u : Machine} {n : Nat}
    (left : NativeRun stop s n t) (right : NativeRun stop s n u) : t = u := by
  induction left generalizing u with
  | done => cases right; rfl
  | next running step rest ih =>
    cases right with
    | next _ other tail =>
      have same := step.deterministic other
      cases same
      exact ih tail

/-- A native run cannot retire another instruction after reaching its stop. -/
theorem NativeRun.stopped {stop : Address} {s t : Machine} {n : Nat}
    (run : NativeRun stop s n t) (atStop : s.regs.get? .PC = some stop) : n = 0 ∧ s = t := by
  cases run with
  | done => exact ⟨rfl, rfl⟩
  | next running _ _ => exact (running atStop).elim

/-- First-arrival native executions have the same final state and length. -/
theorem NativeRun.unique_finished {stop : Address} {s t u : Machine} {n m : Nat}
    (first : NativeRun stop s n t) (second : NativeRun stop s m u)
    (firstStop : t.regs.get? .PC = some stop) (secondStop : u.regs.get? .PC = some stop) :
    t = u ∧ n = m := by
  obtain ⟨remaining, suffix, count⟩ := first.extension second firstStop
  obtain ⟨zero, same⟩ := suffix.stopped secondStop
  subst remaining
  simp only [Nat.add_zero] at count
  exact ⟨same.symm, count.symm⟩

end Discv5.IPFits.RISCV64
