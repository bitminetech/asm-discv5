import Proofs.Discv5SessionPutX86_64ScanReplay
namespace Discv5.SessionFind.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option linter.unnecessarySimpa false

theorem Replay.split_put {base stop : Address} {s t : Cpu} {events : List Access}
    (run : Replay base stop s events t) : ∀ n ≤ events.length, ∃ u,
      Replay base stop s (events.take n) u ∧ Replay base stop u (events.drop n) t := by
  intro n bound
  induction run generalizing n with
  | done s =>
    have : n = 0 := by simpa using bound
    subst n
    exact ⟨s, .done _, .done _⟩
  | @next u t i tail live away fetched rest ih =>
    cases n with
    | zero => exact ⟨u, .done _, by simpa using Replay.next live away fetched rest⟩
    | succ n =>
      have small : n ≤ tail.length := by simpa using bound
      obtain ⟨mid, before, after⟩ := ih n small
      exact ⟨mid, by simpa using Replay.next live away fetched before, by simpa using after⟩

theorem put_all_prefix_stack {base : Address} {a : Authority} {initial u : Cpu} {events : List Access}
    (callee : CheckedCompare) (entry : Entry a initial)
    (baseEq : initial.rip = Discv5.SessionPut.X86_64.findTarget base)
    (upper : initial.regs.rsp.toNat + 8 < 2^64)
    (segment : Replay initial.rip (continuation initial) initial events u) :
    initial.regs.rsp.toNat - 64 ≤ u.regs.rsp.toNat ∧ u.regs.rsp.toNat ≤ initial.regs.rsp.toNat + 8 := by
  obtain ⟨start, prep, ready⟩ := prepare entry
  obtain ⟨finish, scanRun, cursor, sp, result⟩ := scan callee entry 255 0 start (by decide) ready
  obtain ⟨last, restoreRun, lastPC, lastSP, _, _, _, _⟩ := restore entry cursor sp
  have scanCount : scanTrace initial 0 (255+1) = scanTrace initial 0 slotCount := rfl
  rw [scanCount] at scanRun
  have all := (prep.append scanRun).append restoreRun
  obtain ⟨suffix, split, tail⟩ := all.prefix lastPC segment
  have total : events.length ≤ (prepareTrace initial ++ scanTrace initial 0 slotCount ++ restoreTrace initial).length := by
    rw [split, List.length_append]; omega
  have prepSize : (prepareTrace initial).length = 13 := rfl
  by_cases early : events.length ≤ 13
  · exact put_prepare_prefix_stack entry segment early
  have enough : 13 ≤ events.length := by omega
  obtain ⟨mid, before, after⟩ := segment.split_put 13 enough
  have midEq : mid = start := (before.same_length_put prep (by simp [prepSize, enough])).1
  subst mid
  by_cases inScan : (events.drop 13).length ≤ (scanTrace initial 0 slotCount).length
  · have h := put_scan_prefix_window entry baseEq ready scanRun after inScan
    rcases h with h | h
    · rw [h, slot_nat entry (n := 7) (by omega)]; have low := entry.stackLower; omega
    · rw [h, slot_nat entry (n := 8) (by omega)]; have low := entry.stackLower; omega
  · have scanEnough : (scanTrace initial 0 slotCount).length ≤ (events.drop 13).length := by omega
    obtain ⟨mid, part, later⟩ := after.split_put (scanTrace initial 0 slotCount).length scanEnough
    have same : mid = finish := (part.same_length_put scanRun (by simp only [List.length_take]; exact Nat.min_eq_left scanEnough)).1
    subst mid
    have remain : ((events.drop 13).drop (scanTrace initial 0 slotCount).length).length ≤ 8 := by
      simp only [List.length_append, prepSize, List.length_drop] at total ⊢
      have restLength : (restoreTrace initial).length = 8 := rfl
      rw [restLength] at total
      omega
    exact put_restore_prefix_stack entry upper cursor sp later remain
end Discv5.SessionFind.X86_64
