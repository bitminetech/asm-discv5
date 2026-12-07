import Proofs.Discv5CandidateFindRISCV64Guard
import Proofs.Discv5CandidateFindRISCV64Probe
import Proofs.Discv5CandidateFindRISCV64Return

namespace Discv5.CandidateFind.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement savedGpr advanceData)
open Discv5.Reference.CandidateFind hiding slotAddress

local notation "candidateAddress" => Discv5.Reference.CandidateFind.slotAddress

def scanTrace (p : Placement) (s : Machine) (base : Address) (i : Nat) : Nat → List Event
  | 0 => guardTrace s base ++ [callerEvent base 32]
  | n + 1 => guardTrace s base ++ probeTrace p s base i ++
      if idMatches (request p s) (slotData p s) i then [] else scanTrace p s base (i + 1) n

def rangeResult (p : Placement) (s : Machine) (i n : Nat) : Address :=
  (((List.range' i n).find? (idMatches (request p s) (slotData p s))).map (candidateAddress (lookup s))).getD 0

theorem scan_to_result {p : Placement} {initial s : Machine} {base : Address}
    (callee : CheckedCompare) (entry : Entry p initial base) (i n : Nat)
    (enough : i + n = count p initial) (start : LoopState p initial base 17 i s) :
    ∃ t, Replay base (link initial) s (scanTrace p initial base i n) t ∧
      Cursor p initial base 33 t ∧ t.regs.get? .x10 = some (rangeResult p initial i n) := by
  induction n generalizing i s with
  | zero =>
    obtain ⟨u, visited, ready⟩ := guard entry start (by omega)
    rw [if_neg (show ¬ i < count p initial by omega)] at ready
    have p32 := ready.cursor.written (j := 33) entry .x10 0#64 rfl (by decide) (by decide) rfl 0 rfl rfl
    exact ⟨_, visited.append p32.1, p32.2, written_value _ _ (by decide)⟩
  | succ n ih =>
    have listed : i < count p initial := by omega
    obtain ⟨u, checked, ready⟩ := guard entry start (by omega)
    rw [if_pos listed] at ready
    obtain ⟨v, visited, next⟩ := probe callee entry ready listed
    by_cases matched : idMatches (request p initial) (slotData p initial) i = true
    · rw [if_pos matched] at next
      refine ⟨v, ?_, next.1, ?_⟩
      · simpa [scanTrace, matched] using checked.append visited
      · simpa [rangeResult, List.range'_succ, List.find?_cons, matched] using next.2
    · rw [if_neg matched] at next
      obtain ⟨t, scanned, final, value⟩ := ih (i + 1) (by omega) next
      refine ⟨t, ?_, final, ?_⟩
      · simpa [scanTrace, matched] using (checked.append visited).append scanned
      · simpa [rangeResult, List.range'_succ, List.find?_cons, matched] using value

def wholeTrace (p : Placement) (s : Machine) (base : Address) : List Event :=
  prepareTrace s base ++ scanTrace p s base 0 (count p s) ++ exitTrace s base

theorem run_call {p : Placement} {s : Machine} {base : Address} (callee : CheckedCompare) (entry : Entry p s base) :
    ∃ t, Replay base (link s) s (wholeTrace p s base) t ∧
      Frame p s t ∧ t.regs.get? .PC = some (link s) ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧
      (∀ i < 13, savedGpr t i = savedGpr s i) ∧
      t.regs.get? .x10 = some (result (lookup s) (request p s) (slotData p s) (count p s)) := by
  obtain ⟨u, first, ready⟩ := prepare entry
  obtain ⟨v, visited, restore, value⟩ := scan_to_result callee entry 0 (count p s) (by omega) ready
  obtain ⟨t, tail, frame, returned, carried, stack, saved⟩ :=
    exit_candidate_find entry restore.frame restore.pc restore.stackReg restore.spills
  refine ⟨t, (first.append visited).append tail, frame, returned, stack, saved, carried.trans ?_⟩
  simpa [rangeResult, result, find, List.range_eq_range'] using value

end Discv5.CandidateFind.RISCV64
