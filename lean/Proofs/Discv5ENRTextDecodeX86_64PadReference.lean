import Proofs.Discv5ENRTextDecodeX86_64Memory
import Proofs.Discv5ENRTextDecodeX86_64Pad
import Proofs.Discv5ENRTextEthLibLists

set_option linter.unusedSimpArgs false

namespace Discv5.ENRTextDecode.X86_64

open X86 Discv5.Baseline
open Discv5.ENRTextDecode.EthLibBridge (zeroUnused canonical_last last_sextet)

private theorem body_append (m : Mem) (src : Address) (k n : Nat) :
    Discv5.Copy.X86_64.readBytes m src (k+n) =
      Discv5.Copy.X86_64.readBytes m src k ++ Discv5.Copy.X86_64.readBytes m (src+BitVec.ofNat 64 k) n := by
  induction k generalizing src with
  | zero => simp [Discv5.Copy.X86_64.readBytes]
  | succ k ih =>
    rw [show k+1+n = k+n+1 by omega]
    simp only [Discv5.Copy.X86_64.readBytes, List.cons_append, List.cons.injEq, true_and]
    rw [ih, BitVec.add_assoc, show (1 : Address) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add, Nat.add_comm 1 k]

theorem last_byte (m : Mem) (src : Address) (n : Nat) (positive : 0 < n) :
    (Discv5.Copy.X86_64.readBytes m src n).getLast? = some (m.read (tailAddress src n)) := by
  have part := body_append m src (n-1) 1
  rw [show n - 1 + 1 = n by omega] at part
  rw [part, List.getLast?_append]
  rfl

theorem pad_allows_iff {s : Cpu} {sextets : List (BitVec 6)}
    (parsed : (bodyBytes s).mapM alphabet = some sextets) :
    padAllows s.mem (bodyAddress s) (bodySize s) ↔ zeroUnused sextets := by
  have len : sextets.length = bodySize s :=
    (map_alphabet_length parsed).trans (Discv5.Copy.X86_64.readBytes_length _ _ _)
  rw [canonical_last, len]
  unfold padAllows
  by_cases full : bodySize s % 4 < 2
  · simp [full]
  have positive : 0 < bodySize s := by omega
  have last : (bodyBytes s).getLast? = _ := last_byte s.mem (bodyAddress s) (bodySize s) positive
  have value := last_sextet (bodyBytes s) sextets parsed
  rw [last] at value
  let b := s.mem.read (tailAddress (bodyAddress s) (bodySize s))
  have nonempty : sextets.getLast? ≠ none := by
    intro atLast
    have eq := List.getLast?_eq_none_iff.mp atLast
    rw [eq] at len
    simp at len
    omega
  cases h : alphabet b with
  | none => exact False.elim (nonempty (by simpa [b, h] using value))
  | some digit =>
    have lookup : sextets.getLast? = some digit := by simpa [b, h] using value
    have fit := pad_rank_correct b digit h (decide (bodySize s % 2 = 0))
    by_cases even : bodySize s % 2 = 0 <;> simpa [full, even, b, lookup] using fit

theorem pad_observables_stable {m n : Mem} {src : Address} {len : Nat}
    (same : readBytes m src len = readBytes n src len) (base : Address) :
    padTrace base m src len = padTrace base n src len ∧
      (padAllows m src len ↔ padAllows n src len) := by
  unfold padTrace padAllows
  by_cases full : len % 4 < 2
  · simp [full]
  · have positive : 0 < len := by omega
    have sameLast : m.read (tailAddress src len) = n.read (tailAddress src len) := by
      apply Option.some.inj
      rw [← last_byte m src len positive]
      change (readBytes m src len).getLast? = _
      rw [same]
      exact last_byte n src len positive
    simp [full, sameLast]

end Discv5.ENRTextDecode.X86_64
