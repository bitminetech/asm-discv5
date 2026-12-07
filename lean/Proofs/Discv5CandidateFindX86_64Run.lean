import Proofs.Discv5CandidateFindX86_64Probe
import Proofs.Discv5CandidateFindX86_64Finish

namespace Discv5.CandidateFind.X86_64

open X86 Discv5.Baseline Discv5.Reference.CandidateFind
open Discv5.Bucket.X86_64 (spillAddress)

def scanTrace (s : Cpu) (i : Nat) : Nat → List Access
  | 0 => guardTrace s ++ [event s.rip 24]
  | n + 1 => guardTrace s ++ probeTrace s i ++
      if idMatches (request s) (slotData s) i then [] else scanTrace s (i + 1) n

def rangeResult (s : Cpu) (i n : Nat) : Address :=
  (((List.range' i n).find? (idMatches (request s) (slotData s))).map (slotAddress (lookup s))).getD 0

theorem scan_to_result {a : Authority} {initial : Cpu} (callee : CheckedCompare) (entry : Entry a initial)
    {s : Cpu} (i n : Nat) (enough : i + n = count initial) (start : LoopState initial s 10 i) :
    ∃ t, Replay initial.rip (continuation initial) s (scanTrace initial i n) t ∧
      Cursor initial 25 t ∧ t.regs.rsp = spillAddress initial 7 ∧ t.regs.rax = rangeResult initial i n := by
  induction n generalizing i s with
  | zero =>
    obtain ⟨u, visited, ready⟩ := guard entry start (by omega)
    rw [if_neg (show ¬ i < count initial by omega)] at ready
    let t := retire 24 u
    have effect := zeroResult u ready.cursor.live
    have last : Replay initial.rip (continuation initial) u [event initial.rip 24] t ∧ Cursor initial 25 t :=
      effect.atSite entry ready.cursor rfl (ready.cursor.pc ▸ site_add initial.rip 24 25 2 (by decide))
        (congrArg (fun p => (⟨p, 2, none, none⟩ : Access)) ready.cursor.pc)
    exact ⟨t, visited.append last.1, last.2, by dsimp [t]; rw [effect.regs]; exact ready.stackPtr,
      by dsimp [t]; rw [effect.regs]; rfl⟩
  | succ n ih =>
    have listed : i < count initial := by omega
    obtain ⟨u, checked, ready⟩ := guard entry start (by omega)
    rw [if_pos listed] at ready
    obtain ⟨v, visited, next⟩ := probe callee entry listed ready
    by_cases matched : idMatches (request initial) (slotData initial) i = true
    · rw [if_pos matched] at next
      refine ⟨v, ?_, next.1, next.2.1, ?_⟩
      · simpa [scanTrace, matched] using checked.append visited
      · simpa [rangeResult, List.range'_succ, List.find?_cons, matched] using next.2.2
    · rw [if_neg matched] at next
      obtain ⟨t, scanned, final, sp, value⟩ := ih (i + 1) (by omega) next
      refine ⟨t, ?_, final, sp, ?_⟩
      · simpa [scanTrace, matched] using (checked.append visited).append scanned
      · simpa [rangeResult, List.range'_succ, List.find?_cons, matched] using value

def wholeTrace (s : Cpu) : List Access := prepareTrace s ++ scanTrace s 0 (count s) ++ finishTrace s

theorem run_call {a : Authority} {s : Cpu} (callee : CheckedCompare) (entry : Entry a s) :
    ∃ t, Replay s.rip (continuation s) s (wholeTrace s) t ∧ ABIFrame s t ∧
      Frame s t.mem ∧ ambient t = ambient s ∧ t.regs.rax = result (lookup s) (request s) (slotData s) (count s) := by
  obtain ⟨u, first, ready⟩ := prepare entry
  obtain ⟨v, visited, restore, sp, value⟩ := scan_to_result callee entry 0 (count s) (by omega) ready
  obtain ⟨t, tail, frame, outside, state, carried⟩ := finish entry restore sp
  refine ⟨t, (first.append visited).append tail, frame, outside, state, carried.trans ?_⟩
  simpa [rangeResult, result, find, List.range_eq_range'] using value

end Discv5.CandidateFind.X86_64
