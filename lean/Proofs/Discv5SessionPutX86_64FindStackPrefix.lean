import Proofs.Discv5SessionPutX86_64StackPrefix
namespace Discv5.SessionFind.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress)
set_option maxRecDepth 8000

theorem Replay.same_length_put {base stop : Address} {s t u : Cpu} {xs ys : List Access}
    (a : Replay base stop s xs t) (b : Replay base stop s ys u)
    (equal : xs.length = ys.length) : t = u ∧ xs = ys := by
  induction a generalizing u ys with
  | done => cases b with
    | done => exact ⟨rfl,rfl⟩
    | next _ _ _ _ => simp at equal
  | @next s t i xs live away fetched rest ih =>
    cases b with
    | done => simp at equal
    | @next _ u j ys liveB awayB fetchedB restB =>
      have same : i = j := Option.some.inj (fetched.symm.trans fetchedB)
      subst j
      obtain ⟨rfl,rfl⟩ := ih restB (by simpa using equal)
      exact ⟨rfl,rfl⟩

theorem put_prologue_length (s : Cpu) (n : Nat) : (prologueTrace s n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [prologueTrace, ih]

theorem put_prologue_prefix {a : Authority} {s u : Cpu} {events : List Access}
    (entry : Entry a s) (segment : Replay s.rip (continuation s) s events u)
    (short : events.length ≤ 6) :
    u.regs.rsp.toNat = s.regs.rsp.toNat - 8 * events.length := by
  have lower := entry.stackLower
  have run := pushes entry events.length short
  have same := (segment.same_length_put run (put_prologue_length s events.length).symm).1
  rw [same]
  change (spillAddress s events.length).toNat = _
  have n : (BitVec.ofNat 64 (8 * events.length)).toNat = 8 * events.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [spillAddress, BitVec.toNat_sub_of_le (by change (BitVec.ofNat 64 (8 * events.length)).toNat ≤ s.regs.rsp.toNat; rw [n]; omega), n]
end Discv5.SessionFind.X86_64
