import Requirements.Discv5SendWhoareyouRISCV64

namespace Discv5.SendWhoareyou.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.Baseline (Requirements Equal)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 24000
set_option maxHeartbeats 2000000

theorem contract {g : Program} {s : CPU} {m n : RegisterMachine} {actual : Nat}
    {c : Challenge} {plan : Schedule g} {tr : Observation}
    (entry : Entry g s m actual c) (run : Execution plan s actual c m n tr) :
    TraceShape g s actual c tr ∧ Restored m n ∧ SystemRegistersAgree m n ∧
      RAMFrame g.place.ordinary m n ∧ QueueResult g.place s actual c n := by
  obtain ⟨_, _, other, facts⟩ := execute entry.native plan
  obtain ⟨rfl, rfl⟩ := run.unique other
  exact facts

theorem public_trace {g : Program} {s t : CPU} {m n a b : RegisterMachine} {actual : Nat}
    {c d : Challenge} {left right : Schedule g} {u v : Observation}
    (one : Entry g s m actual c) (two : Entry g t n actual d) (pub : SamePublic s t)
    (first : Execution left s actual c m a u) (second : Execution right t actual d n b v) :
    u = v :=
  TraceShape.public pub (contract one first).1 (contract two second).1

theorem baseline : Equal requirements where
  reference := by
    refine ⟨wire_agrees, reference_agrees, ?_, ?_⟩
    · intro cap used c
      refine ⟨fun empty => ?_, reference_short cap used c⟩
      by_contra fits
      rw [reference_fits cap used c (Nat.le_of_not_lt fits)] at empty
      contradiction
    · intro g s m actual c plan n tr entry run
      exact (contract entry run).2.2.2.2
  abi := by
    intro g s m actual c plan n tr entry run
    obtain ⟨_, regs, sys, _⟩ := contract entry run
    exact ⟨regs, sys⟩
  memorySafety := by
    constructor
    · intro g s m actual c plan n tr entry run
      exact ⟨run.safe entry.native entry.loan, (run.preserves entry.native).frame,
        (contract entry run).2.2.2.1⟩
    · intro g s m actual c n tr entry run
      exact run.serial_frame entry.native
  termination := by
    intro g s m actual c plan entry
    obtain ⟨n, tr, run, shape, _⟩ := execute entry.native plan
    exact ⟨n, tr, run, shape.length_bound, fun _ _ other => other.unique run⟩
  concurrency := by
    intro g s m actual c plan entry
    obtain ⟨n, tr, run, _, regs, _, _, result⟩ := execute entry.native plan
    exact ⟨n, tr, run, result, regs, (run.preserves entry.native).frame⟩
  publicTrace := by
    intro g s t m n actual c d left right a b u v
    exact public_trace
  disclosure := by
    intro g s m actual c plan n tr entry run
    exact ⟨(contract entry run).2.2.2.2, run.challenge_unchanged entry.native entry.loan⟩
  timing := by
    intro scalar copy queue g s t m n actual c d left right a b u v one two pub first second
    rw [public_trace one two pub first second]
  effects := by
    intro g s m actual c plan n tr entry run
    exact (run.preserves entry.native).effects

end Discv5.SendWhoareyou.RISCV64

theorem RISCV64.discv5_send_whoareyou.equal :
    Discv5.Baseline.Equal Discv5.SendWhoareyou.RISCV64.requirements :=
  Discv5.SendWhoareyou.RISCV64.baseline
