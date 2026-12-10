import Proofs.Discv5SessionPutARM64ScanLoans
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

theorem scan_events_length (n : Nat) (base table : Address) (slots : Nat → Discv5.SessionFind.Slot) :
    ∀ index oldest, (scanEvents base table slots n index oldest).length ≤ 8*(n+1)+1 := by
  induction n with
  | zero =>
    intro index oldest
    simp only [scanEvents]
    split <;> simp [freeEvents,occupiedEvents]
  | succ n ih =>
    intro index oldest
    simp only [scanEvents]
    split
    · simp [freeEvents]; omega
    · simp only [List.length_append,occupiedEvents,freeEvents,List.length_cons,List.length_nil]
      have h := ih (index+1) (if (slots index).marker.toNat < (slots oldest).marker.toNat then index else oldest)
      omega

theorem select_trace_length {base : Address} {s : State} {slots : Nat → Discv5.SessionFind.Slot}
    {trace : List Access} (eq : trace = [⟨sitePC base (16 : Site),none,none⟩,⟨sitePC base (17 : Site),none,none⟩] ++
      (if s.readReg64 .x0 = 0#64 then
        [⟨sitePC base (18 : Site),some (s.readReg64 (.gpr 28)+8#64,8),none⟩] ++
        setupEvents base 0 7 ++ scanEvents base (s.mem.read64 (s.readReg64 (.gpr 28)+8#64)+0x30db0#64) slots 255 0 0 else [])) :
    trace.length ≤ 2059 := by
  rw [eq]
  split
  · have h := scan_events_length 255 base (s.mem.read64 (s.readReg64 (.gpr 28)+8#64)+0x30db0#64) slots 0 0
    simp only [List.length_append,List.length_cons,List.length_nil] at *
    simp [setupEvents] at *
    omega
  · simp
end Discv5.SessionPut.ARM64
