import Proofs.Discv5RequestMessageRISCV64DistanceRound

namespace Discv5.RequestMessage.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)

set_option maxRecDepth 4096

def distanceConditionTrace (s : Machine) (base : Address) : List Access :=
  [event base 39 (request s + 136#64), event base 40]

def distanceLoopTrace (p : Placement) (s : Machine) (base : Address) (n : Nat) : Nat → List Access
  | 0 => distanceConditionTrace s base
  | fuel + 1 => (distanceConditionTrace s base ++ distanceRoundTrace p s base n) ++
      distanceLoopTrace p s base (n + 1) fuel

theorem findnode_loop {p : Placement} {initial s : Machine} {base : Address} {n : Nat}
    (entry : Entry p initial base) (checked : Equal RLPUInt.RISCV64.requirements)
    (scan : ScanCursor p initial base 39 s n)
    (small : distanceCount p initial ≤ 3) (fuel : Nat) (remaining : n + fuel = distanceCount p initial)
    (agrees : TempAgrees p initial s 10 (distanceBodySoFar p initial n))
    (identifier : TempAgrees p initial s 0 (idBytes p initial)) :
    ∃ t, Replay base (link initial) s (distanceLoopTrace p initial base n fuel) t ∧
      ScanCursor p initial base 49 t (distanceCount p initial) ∧
      TempAgrees p initial t 10 (distanceBody (distances p initial)) ∧
      TempAgrees p initial t 0 (idBytes p initial) ∧ (distanceLoopTrace p initial base n fuel).length ≤ 2 + 84 * fuel ∧
      ∀ k, n ≤ k → k < distanceCount p initial → TraceGranted p initial base (distanceScalarTrace p initial base k) := by
  induction fuel generalizing n s with
  | zero =>
    have equal : n = distanceCount p initial := by omega
    subst n
    obtain ⟨t, run, next, memory⟩ := findnode_branch entry scan (Nat.le_refl _)
    have completeDistances : (distances p initial).take (distanceCount p initial) = distances p initial := by
      rw [← distance_list_length p initial]
      exact List.take_length
    refine ⟨t, run.raw, ?_, ?_, ?_, by change 2 ≤ 2 + 84 * 0; decide, ?_⟩
    · simpa only [if_true] using next
    · change TempAgrees p initial t 10 (distanceBody (distances p initial))
      intro i
      change ((t.mem[(p.physical _).toNat]?).getD 0) = _
      rw [memory]
      have full : distanceBodySoFar p initial (distanceCount p initial) = distanceBody (distances p initial) := by
        unfold distanceBodySoFar
        rw [completeDistances]
      rw [full] at agrees
      exact agrees i
    · intro i
      change ((t.mem[(p.physical _).toNat]?).getD 0) = _
      rw [memory]
      exact identifier i
    · intro k low high
      omega
  | succ fuel ih =>
    have less : n < distanceCount p initial := by omega
    obtain ⟨middle, branched, next, mem⟩ := findnode_branch entry scan (by omega)
    rw [if_neg (Nat.ne_of_lt less)] at next
    have midBytes : TempAgrees p initial middle 10 (distanceBodySoFar p initial n) := by
      intro i
      change ((middle.mem[(p.physical _).toNat]?).getD 0) = _
      rw [mem]
      exact agrees i
    have midId : TempAgrees p initial middle 0 (idBytes p initial) := by
      intro i
      change ((middle.mem[(p.physical _).toNat]?).getD 0) = _
      rw [mem]
      exact identifier i
    obtain ⟨after, path, continued, sec, id, count, currentSafe⟩ :=
      distance_round entry next checked less small midBytes midId
    obtain ⟨t, run, arrived, body, ident, rest, restSafe⟩ := ih continued (by omega) sec id
    refine ⟨t, (branched.raw.append path).append run, arrived, body, ident, ?_, ?_⟩
    · simp only [distanceLoopTrace, distanceConditionTrace, List.length_append, List.length_cons, List.length_nil]
      omega
    · intro k low high
      by_cases eq : k = n
      · subst k
        exact currentSafe
      · exact restSafe k (by omega) high

end Discv5.RequestMessage.RISCV64
