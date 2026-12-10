import Proofs.Discv5SessionPutX86_64Entry
namespace Discv5.SessionPut.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress)
set_option maxRecDepth 8000

theorem Replay.same_length {base stop : Address} {s t u : Cpu} {xs ys : List Access}
    (a : Replay base stop s xs t) (b : Replay base stop s ys u)
    (equal : xs.length = ys.length) : t = u ∧ xs = ys := by
  induction a generalizing u ys with
  | done => cases b with
    | done => exact ⟨rfl, rfl⟩
    | next _ _ _ _ => simp at equal
  | @next s t i xs live away fetched rest ih =>
    cases b with
    | done => simp at equal
    | @next _ u j ys liveB awayB fetchedB restB =>
      have same : i = j := Option.some.inj (fetched.symm.trans fetchedB)
      subst j
      obtain ⟨rfl, rfl⟩ := ih restB (by simpa using equal)
      exact ⟨rfl,rfl⟩

theorem prologue_trace_length (s : Cpu) (n : Nat) : (prologueTrace s n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [prologueTrace, ih]

theorem prologue_prefix_stack {authority : Discv5.SessionFind.X86_64.Authority}
    {g1 g2 : Discv5.Copy.X86_64.Grants} {stop : Address} {s u : Cpu} {before : List Access}
    (entry : Discv5.SessionPut.ExpectedX86_64.EntryPolicy authority g1 g2 stop s)
    (segment : Replay s.rip stop s before u) (short : before.length ≤ 6) :
    u.regs.rsp.toNat = s.regs.rsp.toNat - 8 * before.length := by
  have p := expected_stage entry.termination.stage
  have lower := entry.lower
  have loaded (j : Nat) (hj : j < before.length) : ImageLoaded s.rip (afterPush s j).mem :=
    afterPush_image s j (by omega) p.loaded p.pushApart
  have away (j : Nat) (hj : j < before.length) : (afterPush s j).rip ≠ stop :=
    p.code.away ⟨j, by omega⟩
  have run := pushes p.live before.length short loaded away
  have same := (segment.same_length run (prologue_trace_length s before.length).symm).1
  rw [same]
  change (spillAddress s before.length).toNat = _
  have n : (BitVec.ofNat 64 (8 * before.length)).toNat = 8 * before.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [spillAddress, BitVec.toNat_sub_of_le (by change (BitVec.ofNat 64 (8 * before.length)).toNat ≤ s.regs.rsp.toNat; rw [n]; omega), n]
end Discv5.SessionPut.X86_64
