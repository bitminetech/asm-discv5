import Proofs.Discv5SessionPutRISCV64ScanStep

namespace Discv5.SessionPut.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.SessionFind.RISCV64 (slotAddress slotData request endpointBytes)
open Discv5.SessionFind (slotCount reference)

structure CountPosition (p : Placement) (s t : Machine) (base : Address) (u : Machine)
    (i n best : Nat) : Prop where
  read : ScanRead p s t base (if n = 0 then 34 else 26) u
  location : u.regs.get? .x21 = some (slotAddress (table p s) (i + 1))
  remaining : u.regs.get? .x22 = some (BitVec.ofNat 64 n)
  oldest : u.regs.get? .x23 = some (slotAddress (table p s) best)

theorem advance_scan {p : Placement} {s t u : Machine} {base : Address} {i n best : Nat}
    (entry : Entry p s base) (cursor : ScanRead p s t base 31 u)
    (location : u.regs.get? .x21 = some (slotAddress (table p s) i))
    (oldest : u.regs.get? .x23 = some (slotAddress (table p s) best))
    (remaining : u.regs.get? .x22 = some (BitVec.ofNat 64 (n + 1)))
    (fits : n < slotCount) :
    ∃ v trace, PatchSegment p s base u trace v ∧ trace.length = 3 ∧ GrantedTrace p s base trace ∧
      trace = [event base 31, event base 32, event base 33] ∧ CountPosition p s t base v i n best := by
  let first := prepared base 31 u
  have atSlot : first.regs.get? .x21 = some (slotAddress (table p s) i) :=
    (read_put_other _ _ _ _ (by decide)).trans location
  have slotRead : (rX_bits (.Regidx 21)).run first = .ok (slotAddress (table p s) i) first := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read first .x21 _ atSlot]
  obtain ⟨a, c⟩ := cursor.cursor.addAt (j := 32) entry .x21 (slotAddress (table p s) (i + 1)) rfl (by decide)
    (.Regidx 21) (.Regidx 21) (slotAddress (table p s) i) 112 slotRead
    (by change (wX_bits (.Regidx 21) (slotAddress (table p s) i + 112#64)).run first = _
        rw [slot_next]; rfl) rfl rfl
  let moved := writeAdvance base 31 32 u .x21 (slotAddress (table p s) (i + 1))
  let second := prepared base 32 moved
  have atCount : second.regs.get? .x22 = some (BitVec.ofNat 64 (n + 1)) := by
    simp (config := {decide := true}) only [second, moved, writeAdvance, prepared, read_put_other, remaining]
  have countRead : (rX_bits (.Regidx 22)).run second = .ok (BitVec.ofNat 64 (n + 1)) second := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read second .x22 _ atCount]
  have dec : BitVec.ofNat 64 (n + 1) + (-1#64) = BitVec.ofNat 64 n := by
    rw [BitVec.ofNat_add, BitVec.add_assoc]
    exact BitVec.add_zero _
  obtain ⟨b, c'⟩ := c.addAt (j := 33) entry .x22 (BitVec.ofNat 64 n) rfl (by decide)
    (.Regidx 22) (.Regidx 22) (BitVec.ofNat 64 (n + 1)) (-1) countRead
    (by change (wX_bits (.Regidx 22) (BitVec.ofNat 64 (n + 1) + (-1#64))).run second = _
        rw [dec]; rfl) rfl rfl
  let last := writeAdvance base 32 33 moved .x22 (BitVec.ofNat 64 n)
  let third := prepared base 33 last
  have remainingReg : third.regs.get? .x22 = some (BitVec.ofNat 64 n) := by
    simp (config := {decide := true}) only [third, last, writeAdvance, prepared, read_put_other, read_put]
  have readCount : (rX_bits (.Regidx 22)).run third = .ok (BitVec.ofNat 64 n) third := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read third .x22 _ remainingReg]
  let j : Index := if n = 0 then 34 else 26
  have edge : if condition .BNE (BitVec.ofNat 64 n) 0 then
      sitePC base 33 + (-24#13).signExtend 64 = sitePC base j else fall base 33 = sitePC base j := by
    by_cases endRun : n = 0
    · subst n
      change fall base 33 = sitePC base 34
      exact fall_site rfl
    · have nonzero : BitVec.ofNat 64 n ≠ 0 := by
        intro equal
        have same := congrArg BitVec.toNat equal
        have fit : n < 2^64 := by change n < 256 at fits; omega
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit] at same
        exact endRun same
      rw [if_pos (show condition .BNE (BitVec.ofNat 64 n) 0 = true from bne_iff_ne.mpr nonzero)]
      unfold j
      rw [if_neg endRun]
      exact scan_taken base
  obtain ⟨branch, after⟩ := c'.branchAt (j := j) entry .BNE (-24) (.Regidx 22) (.Regidx 0)
    (BitVec.ofNat 64 n) 0 readCount rfl rfl edge
  have movedQuiet := cursor.write .x21 (slotAddress (table p s) (i + 1))
    (.inr (.inr (.inr (.inl rfl)))) c
  have lastQuiet := movedQuiet.write .x22 (BitVec.ofNat 64 n)
    (.inr (.inr (.inr (.inr (.inl rfl))))) c'
  refine ⟨_, _, a.append (b.append branch), rfl,
    (grant_pure entry 31 rfl rfl).append ((grant_pure entry 32 rfl rfl).append (grant_pure entry 33 rfl rfl)),
    rfl, lastQuiet.branch after, ?_, ?_, ?_⟩
  all_goals
    simp (config := {decide := true}) only [jumpTo, writeAdvance, prepared, read_put_other, read_put, oldest]

private theorem take_oldest {p : Placement} {s t u : Machine} {base : Address} {i best : Nat}
    (entry : Entry p s base) (endRun : CountPosition p s t base u i 0 best) :
    ∃ v trace, PatchSegment p s base u trace v ∧ trace.length = 1 ∧ GrantedTrace p s base trace ∧ trace = [event base 34] ∧ Selected p s t base v best := by
  let first := prepared base 34 u
  have oldest : first.regs.get? .x23 = some (slotAddress (table p s) best) :=
    (read_put_other _ _ _ _ (by decide)).trans endRun.oldest
  have oldestRead : (rX_bits (.Regidx 23)).run first = .ok (slotAddress (table p s) best) first := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read first .x23 _ oldest]
  have read : ScanRead p s t base 34 u := endRun.read
  obtain ⟨path, c⟩ := read.cursor.moveAt (j := 35) entry .x21 (slotAddress (table p s) best)
    rfl (by decide) (.Regidx 23) (.Regidx 21) (slotAddress (table p s) best) oldestRead rfl rfl rfl
  exact ⟨_, _, path, rfl, grant_pure entry 34 rfl rfl, rfl, read.write .x21 _ (.inr (.inr (.inr (.inl rfl)))) c,
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)⟩

def evictionTrace (p : Placement) (s : Machine) (base : Address) : Nat → Nat → Nat → List Access
  | 0, _, _ => [event base 34]
  | n + 1, i, best =>
    markerTrace base (slotAddress (table p s) i) ++
      if (slotData p s i).marker = 0 then [] else
        oldestTrace base (slotAddress (table p s) best)
          (decide ((slotData p s i).marker.toNat < (slotData p s best).marker.toNat)) ++
        [event base 31, event base 32, event base 33] ++ evictionTrace p s base n (i + 1) (oldestAfter p s i best)

theorem run_scan {p : Placement} {s t : Machine} {base : Address}
    (entry : Entry p s base) (found : Found p s base t)
    (n i best : Nat) (u : Machine)
    (positive : 0 < n) (fits : i + n ≤ slotCount) (validBest : best < slotCount)
    (input : ScanLoop p s t base u i n best) :
    ∃ v trace, PatchSegment p s base u trace v ∧ trace.length ≤ 8 * n + 1 ∧ GrantedTrace p s base trace ∧
      trace = evictionTrace p s base n i best ∧
      Selected p s t base v (chooseFreeOrOldest (slotData p s) n i best) := by
  induction n generalizing i best u with
  | zero => omega
  | succ n ih =>
    have validI : i < slotCount := by omega
    obtain ⟨start, before, two, headGrant, headEq, read, pos, old, cnt, mark⟩ := branch_current_marker entry found input validI
    by_cases free : (slotData p s i).marker = 0
    · simp only [if_pos free] at before read pos
      refine ⟨_, start, before, by omega, headGrant, ?_, ?_⟩
      · simpa [evictionTrace, free] using headEq
      simp only [chooseFreeOrOldest, beq_iff_eq, free, if_true]
      exact ⟨read, pos⟩
    · simp only [if_neg free] at before read pos old cnt mark
      obtain ⟨v, middle, bytes, three, middleGrant, middleEq, after, a, b, c⟩ :=
        compare_oldest entry found ⟨read, pos, old, cnt, mark⟩ validBest
      have validOldest : oldestAfter p s i best < slotCount := by
        unfold oldestAfter
        split <;> omega
      obtain ⟨w, ending, advancePath, next, advanceGrant, advanceEq, advance⟩ := advance_scan entry after a b c (by omega)
      have eq : chooseFreeOrOldest (slotData p s) (n + 1) i best =
          chooseFreeOrOldest (slotData p s) n (i + 1) (oldestAfter p s i best) := by
        simp only [chooseFreeOrOldest, beq_iff_eq, free, ↓reduceIte, oldestAfter]
      by_cases zero : n = 0
      · subst n
        obtain ⟨final, tail, ret, one, tailGrant, tailEq, chosen⟩ := take_oldest entry advance
        refine ⟨final, _, before.append (bytes.append (advancePath.append ret)), ?_,
          headGrant.append (middleGrant.append (advanceGrant.append tailGrant)), ?_, ?_⟩
        · simp only [List.length_append]; omega
        · simp only [evictionTrace, if_neg free, headEq, middleEq, advanceEq, tailEq, List.append_assoc]
        · rwa [eq]
      · have again : ScanRead p s t base 26 w := by simpa only [if_neg zero] using advance.read
        obtain ⟨final, tail, ret, tailBound, tailGrant, tailEq, chosen⟩ := ih (i + 1) (oldestAfter p s i best) w
          (Nat.pos_of_ne_zero zero) (by omega) validOldest ⟨again, advance.location, advance.oldest, advance.remaining⟩
        refine ⟨final, _, before.append (bytes.append (advancePath.append ret)), ?_,
          headGrant.append (middleGrant.append (advanceGrant.append tailGrant)), ?_, eq.symm ▸ chosen⟩
        · simp only [List.length_append]
          omega
        · simp only [evictionTrace, if_neg free, headEq, middleEq, advanceEq, tailEq, List.append_assoc]


def selectTrace (p : Placement) (s : Machine) (base : Address) : List Access :=
  match reference (slotData p s) (request p s) (endpointBytes p s) with
  | some _ => [event base 18, event base 19]
  | none => scanStartTrace s base ++ evictionTrace p s base slotCount 0 0

theorem select_slot {p : Placement} {s t : Machine} {base : Address}
    (entry : Entry p s base) (found : Found p s base t) :
    ∃ v trace, PatchSegment p s base t trace v ∧ trace.length ≤ 2057 ∧ GrantedTrace p s base trace ∧
      trace = selectTrace p s base ∧ Selected p s t base v (selected (slotData p s) (request p s) (endpointBytes p s)) := by
  cases lookup : reference (slotData p s) (request p s) (endpointBytes p s) with
  | some i =>
    obtain ⟨v, trace, run, count, grant, eq, ready⟩ := choose_hit entry found lookup
    exact ⟨v, trace, run, by omega, grant, by simpa only [selectTrace, lookup] using eq, by simpa only [selected, lookup] using ready⟩
  | none =>
    obtain ⟨u, start, prepare, startCount, startGrant, startEq, loop⟩ := start_scan entry found lookup
    obtain ⟨v, events, scan, bound, scanGrant, scanEq, chosen⟩ :=
      run_scan entry found slotCount 0 0 u (by decide) (by decide) (by decide) loop
    refine ⟨v, start ++ events, prepare.append scan, ?_, startGrant.append scanGrant, ?_, ?_⟩
    · simp only [List.length_append]
      change events.length ≤ 8 * 256 + 1 at bound
      omega
    · simp only [selectTrace, lookup, startEq, scanEq]
    · simpa only [selected, lookup] using chosen

end Discv5.SessionPut.RISCV64
