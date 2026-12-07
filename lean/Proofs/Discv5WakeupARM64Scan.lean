import Proofs.Discv5WakeupARM64Round

namespace Discv5.Wakeup.ARM64

open Arm64 Discv5.Baseline
open Discv5.Action.ARM64 (sitePC)
open Discv5.Bucket.ARM64 (Access)

def requestAt (memory : Memory) (address : Address) : Request :=
  ⟨memory.read8 (address+124), memory.read64 (address+128)⟩

def requestsAt (memory : Memory) (address : Address) : Nat → List Request
  | 0 => []
  | n + 1 => requestAt memory address :: requestsAt memory (address + 152) n

def selectRequest (current : Address) (request : Request) : Address :=
  if request.state ≠ 0 && request.deadline < current then request.deadline else current

def ScanReadable (memory : Memory) (address : Address) : Nat → Prop
  | 0 => True
  | n + 1 =>
    memory.canRead (address + 124) 1 = true ∧
    ((requestAt memory address).state ≠ 0#8 → memory.canRead (address + 128) 8 = true) ∧
    ScanReadable memory (address + 152) n

def slotTrace (base address : Address) (active : Bool) : List Access :=
  [⟨sitePC base 20, some (address + 124, 1), none⟩, ⟨sitePC base 21, none, none⟩] ++
  (if active then activeSlotTrace base address else []) ++ advanceSlotTrace base

def scanTrace (base address : Address) (memory : Memory) : Nat → List Access
  | 0 => []
  | n + 1 =>
    slotTrace base address (decide ((requestAt memory address).state ≠ 0#8)) ++
      scanTrace base (address + 152) memory n

theorem block_trace (base : Address) (s : State) :
    blockTrace base s = slotTrace base (slot s) (decide ((requestAt s.mem (slot s)).state ≠ 0#8)) := by
  by_cases empty : s.mem.read8 (slot s + 124#64) = 0#8 <;>
    simp [blockTrace, slotTrace, activeSlotTrace, advanceSlotTrace, requestAt, marker, empty]

theorem scan_slots {base stop : Address} {s : State} (n : Nat) (bound : n < 2^64)
    (cursor : Cursor base stop (if n = 0 then 28 else 20) s)
    (known : counter s = BitVec.ofNat 64 n)
    (readable : ScanReadable s.mem (slot s) n) :
    ∃ t, Replay base stop s (scanTrace base (slot s) s.mem n) t ∧ Cursor base stop 28 t ∧
      t.mem = s.mem ∧ t.readReg64 (.gpr 28) = s.readReg64 (.gpr 28) ∧
      t.readReg64 (.gpr 20) = (requestsAt s.mem (slot s) n).foldl selectRequest (s.readReg64 (.gpr 20)) ∧ ContextPreserved s t := by
  induction n generalizing s with
  | zero => exact ⟨s, .done s, cursor, rfl, rfl, rfl, ⟨rfl,rfl,rfl,rfl⟩⟩
  | succ n ih =>
    change Cursor base stop 20 s at cursor
    obtain ⟨t, replay, next, memory, address, num, arg, value, frame⟩ := one_round cursor readable.1 readable.2.1
    have one : counter s = 1#64 ↔ n = 0 := by
      rw [known, ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
      change n + 1 = 1 ↔ n = 0
      omega
    have next' : Cursor base stop (if n = 0 then 28 else 20) t := by
      simpa only [roundNext, one] using next
    have num' : counter t = BitVec.ofNat 64 n := by
      rw [num, known, BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    have scope : ScanReadable t.mem (slot t) n := by
      rw [memory, address]
      exact readable.2.2
    obtain ⟨final, run, finish, same, argv, wake, finalFrame⟩ := ih (s:=t) (by omega) next' num' scope
    refine ⟨final, ?_, finish, same.trans memory, argv.trans arg, ?_, frame.trans finalFrame⟩
    · rw [memory, address] at run
      rw [block_trace] at replay
      exact replay.append run
    · rw [wake, memory, address, value]
      change List.foldl selectRequest _ (requestsAt s.mem (slot s + 152) n) =
        List.foldl selectRequest (selectRequest _ (requestAt s.mem (slot s))) (requestsAt s.mem (slot s + 152) n)
      congr 1
      unfold selectRequest selectEarlier requestAt
      change (if marker s = 0#8 then _ else _) = (if _ then _ else _)
      by_cases empty : s.mem.read8 (slot s + 124#64) = 0#8 <;> simp [marker, deadline, empty]

end Discv5.Wakeup.ARM64
