import Proofs.Discv5OwnedKeyRISCV64Scan
import Proofs.Discv5OwnedKeyRISCV64Return
import Proofs.Discv5OwnedKeyRISCV64Deterministic
import Requirements.Discv5OwnedKeyRISCV64

namespace Discv5.OwnedKey.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement)

set_option maxRecDepth 4096

def fullTrace (p : Placement) (s : Machine) (base : Address) : List Access :=
  prepareTrace s base ++ scanTrace p s base 0 6 ++ exitTrace s base

private theorem probe_bound (s : Machine) (base : Address) (i : Candidate) :
    (probeTrace s base i).length ≤ 95 := by
  unfold probeTrace
  split
  · have small : count i ≤ 9 := (by decide +kernel : ∀ j : Candidate, count j ≤ 9) i
    simp only [argumentTrace, compareEvents, List.length_append, List.length_map,
      Discv5.Model.ByteEqual.RISCV64.callTrace_length, List.length_cons, List.length_nil]
    omega
  · simp

private theorem scan_bound (p : Placement) (s : Machine) (base : Address) (index count : Nat) :
    (scanTrace p s base index count).length ≤ 98 * count + 1 := by
  induction count generalizing index with
  | zero => simp [scanTrace]
  | succ count ih =>
    unfold scanTrace
    have probe := probe_bound s base (candidate index)
    split
    · simp only [List.length_append, List.length_nil]
      omega
    · simp only [List.length_append, List.length_cons, List.length_nil]
      have later := ih (index + 1)
      omega

theorem trace_bound (p : Placement) (s : Machine) (base : Address) :
    (fullTrace p s base).length ≤ 630 := by
  have prep : (prepareTrace s base).length = 19 := rfl
  have tail : (exitTrace s base).length = 15 := rfl
  have scan := scan_bound p s base 0 6
  rw [fullTrace, List.length_append, List.length_append, prep, tail]
  change (scanTrace p s base 0 6).length ≤ 589 at scan
  omega

structure Verified (p : Placement) (s t : Machine) (base : Address) : Prop where
  completed : Completed base s t (fullTrace p s base)
  result : t.regs.get? .x10 = some (result p s)
  abi : ABI s t
  frame : Frame p s t

theorem verified {p : Placement} {s : Machine} {base : Address}
    (callee : CheckedCompare) (entry : Entry p s base) : ∃ t, Verified p s t base := by
  obtain ⟨start, prefixRun, ready⟩ := prepare entry
  obtain ⟨before, body, exit, result⟩ := scan callee entry 5 0 start (by decide) ready
  obtain ⟨last, tail, frame, returned, output, stack, saves⟩ :=
    exit_owned_key entry exit.frame exit.pc exit.stack exit.memory
  exact ⟨last, ⟨(prefixRun.raw.append body).append tail.raw, returned⟩, output.trans (result.trans (congrArg some (result_scan p s).symm)),
    ⟨returned, stack, saves, frame.stable.1⟩, frame⟩

theorem verified_completed {p : Placement} {s t : Machine} {base : Address} {events : List Access}
    (callee : CheckedCompare) (entry : Entry p s base) (run : Completed base s t events) :
    Verified p s t base ∧ events = fullTrace p s base := by
  obtain ⟨expected, witness⟩ := verified callee entry
  obtain ⟨rfl, traceEq⟩ := run.1.unique entry witness.completed.1 run.2 witness.completed.2
  exact ⟨witness, traceEq⟩

end Discv5.OwnedKey.RISCV64
