import Proofs.Discv5WakeupRISCV64Round

namespace Discv5.Wakeup.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

def scanReadable (p : Placement) (initial : Machine) (pointer : Address) : Nat → Prop
  | 0 => True
  | n + 1 => (timerState p initial).Contains (pointer + 124#64) ∧
    Span (timerState p initial) (pointer + 128#64) 8 ∧
    (pointer + 128#64).toNat % 8 = 0 ∧ scanReadable p initial (pointer + 152#64) n

def scanTrace (p : Placement) (s : Machine) (base pointer : Address) : Nat → List Discv5.Bucket.RISCV64.Access
  | 0 => []
  | n + 1 => slotTrace p s base pointer ++ [event base 27, event base 28, event base 29] ++
    scanTrace p s base (pointer + 152#64) n

def scanResult (p : Placement) (s : Machine) (pointer current : Address) : Nat → Address
  | 0 => current
  | n + 1 => scanResult p s (pointer + 152#64) (selected p s pointer current) n

theorem scanTrace_same {p : Placement} {s t : Machine} (same : t.mem = s.mem) (base pointer : Address) (n : Nat) :
    scanTrace p t base pointer n = scanTrace p s base pointer n := by
  induction n generalizing pointer with
  | zero => rfl
  | succ n ih =>
    simp only [scanTrace, slotTrace, markerAt, same_view same, ih]
    rfl

theorem scanResult_same {p : Placement} {s t : Machine} (same : t.mem = s.mem) (pointer current : Address) (n : Nat) :
    scanResult p t pointer current n = scanResult p s pointer current n := by
  induction n generalizing pointer current with
  | zero => rfl
  | succ n ih => simp only [scanResult, ih, selected, markerAt, deadlineAt, readWord,
      Discv5.Action.RISCV64.readWord, same_view same]

theorem scan_slots {p : Placement} {initial s : Machine} {base : Address} (n : Nat)
    (bound : n < 2^64) (entry : FrameEntry p initial base)
    (cursor : Cursor p initial base (if n = 0 then 30 else 19) s)
    (pointer current : Address) (havePointer : Gpr.read s .t1 = some pointer)
    (haveCurrent : Gpr.read s .s0 = some current) (haveCount : Gpr.read s .t2 = some (BitVec.ofNat 64 n))
    (readable : scanReadable p initial pointer n) :
    ∃ t, Replay base (link initial) s (scanTrace p s base pointer n) t ∧ Cursor p initial base 30 t ∧
      Gpr.read t .s0 = some (scanResult p s pointer current n) ∧ t.mem = s.mem ∧
      ∀ reg : Gpr, reg ≠ .s0 → reg ≠ .a3 → reg ≠ .a4 → reg ≠ .t1 → reg ≠ .t2 → reg.read t = reg.read s := by
  induction n generalizing s pointer current with
  | zero => exact ⟨s, .done s, cursor, haveCurrent, rfl, fun _ _ _ _ _ _ => rfl⟩
  | succ n ih =>
    have at19 : Cursor p initial base 19 s := cursor
    obtain ⟨m, round, next, value, ptr, count, same, kept⟩ :=
      one_round entry at19 pointer current (BitVec.ofNat 64 (n+1)) havePointer haveCurrent haveCount
        readable.1 readable.2.1 readable.2.2.1
    have countEq : BitVec.ofNat 64 (n+1) - 1#64 = BitVec.ofNat 64 n := by
      rw [BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    have isZero : BitVec.ofNat 64 n = 0#64 ↔ n = 0 := by
      rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2^64)]
      simp
    rw [countEq] at next count
    have next' : Cursor p initial base (if n = 0 then 30 else 19) m := by simpa [isZero] using next
    obtain ⟨t, rest, finish, result, memory, final⟩ := ih (s:=m) (by omega) next' (pointer + 152#64)
      (selected p s pointer current) ptr value count readable.2.2.2
    refine ⟨t, ?_, finish, ?_, memory.trans same, ?_⟩
    · rw [scanTrace_same same] at rest
      exact round.append rest
    · rw [scanResult_same same] at result
      exact result
    · intro reg a b c d e
      exact (final reg a b c d e).trans (kept reg a b c d e)


def requestAt (p : Placement) (s : Machine) (pointer : Address) : Discv5.Wakeup.Request :=
  ⟨markerAt p s pointer, deadlineAt p s pointer⟩

def requestsAt (p : Placement) (s : Machine) (pointer : Address) : Nat → List Discv5.Wakeup.Request
  | 0 => []
  | n + 1 => requestAt p s pointer :: requestsAt p s (pointer + 152#64) n

def selectRequest (current : Address) (request : Discv5.Wakeup.Request) : Address :=
  if request.state ≠ 0 && request.deadline < current then request.deadline else current

theorem selected_reference (p : Placement) (s : Machine) (pointer current : Address) :
    selected p s pointer current = selectRequest current (requestAt p s pointer) := by
  unfold selected selectRequest requestAt
  by_cases empty : markerAt p s pointer = 0#8 <;> simp [empty]

theorem scan_reference (p : Placement) (s : Machine) (pointer current : Address) (n : Nat) :
    scanResult p s pointer current n = (requestsAt p s pointer n).foldl selectRequest current := by
  induction n generalizing pointer current with
  | zero => rfl
  | succ n ih =>
    simp only [scanResult, requestsAt, List.foldl_cons, ← selected_reference]
    exact ih _ _

end Discv5.Wakeup.RISCV64
