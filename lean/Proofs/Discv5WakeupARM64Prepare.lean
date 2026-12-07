import Proofs.Discv5WakeupARM64ScanEntry

namespace Discv5.Wakeup.ARM64

open Arm64 Discv5.Baseline
open Discv5.Action.ARM64 (sitePC)
open Discv5.Bucket.ARM64 (Access pushed setupTrace)

def statePointer (s : State) : Address := s.mem.read64 (scratchStateField (s.readReg64 .x0))
def pingTime (s : State) : Address := s.mem.read64 (pingAddress (statePointer s))
def refreshTime (s : State) : Address := s.mem.read64 (refreshAddress (statePointer s))
def requests (s : State) : List Request := requestsAt s.mem (statePointer s + requestOffset) 32

def beforeActionTrace (base : Address) (s : State) : List Access :=
  initialReadTrace base (s.readReg64 .x0) (statePointer s) (refreshTime s) ++
    [14,15,16,17,18,19].map (plain base) ++ scanTrace base (statePointer s + requestOffset) s.mem 32 ++
      [28,29,30,31].map (plain base)

theorem choose_initial_reference (ping refresh : Address) :
    chooseInitial ping refresh = (if refresh ≠ 0 && refresh < ping then refresh else ping) := by
  unfold chooseInitial selectEarlier
  by_cases zero : refresh = 0#64
  · subst refresh
    simp
  · simp [zero]

theorem invoke_from_start {base stop : Address} {s : State} (cursor : Cursor base stop 7 s)
    (header : s.mem.canRead (scratchStateField (s.readReg64 .x0)) 8 = true)
    (ping : s.mem.canRead (pingAddress (statePointer s)) 8 = true)
    (refresh : s.mem.canRead (refreshAddress (statePointer s)) 8 = true)
    (readable : ScanReadable s.mem (statePointer s + requestOffset) 32) :
    ∃ t, Replay base stop s (beforeActionTrace base s) t ∧
      t.pc = actionPC base ∧ t.readReg64 .lr = actionResume base ∧ t.mem = s.mem ∧
      t.readReg64 .x0 = s.readReg64 .x0 ∧ t.readReg64 .x1 = kind ∧
      t.readReg64 .x2 = BitVec.ofNat 64 length ∧
      t.readReg64 (.gpr 20) = earliest (pingTime s) (refreshTime s) (requests s) ∧ ContextPreserved s t := by
  obtain ⟨u, first, ready, same, stateReg, scratch, initial, earlyFrame⟩ := read_initial cursor header ping refresh
  obtain ⟨second, scan, mem, pointer, count, wake, arg, initFrame⟩ := scan_entry ready
  have span : ScanReadable (scanEntry base u).mem (slot (scanEntry base u)) 32 := by
    rw [mem, same, pointer, stateReg]
    exact readable
  obtain ⟨v, third, at28, scanMemory, scanArg, scanWake, scanFrame⟩ := scan_slots 32 (by decide) scan count span
  obtain ⟨fourth, pc, link, go, action, len, finalWake, finalMem, actionFrame⟩ := invoke_action at28
  rw [mem, same, pointer, stateReg] at third
  have startValue : selectRequest = fun time request =>
      if request.state ≠ 0 && request.deadline < time then request.deadline else time := rfl
  refine ⟨_, ?_, pc, link, finalMem.trans (scanMemory.trans (mem.trans same)),
    go.trans (scanArg.trans (arg.trans scratch)), action, len, finalWake.trans ?_, earlyFrame.trans (initFrame.trans (scanFrame.trans actionFrame))⟩
  · simpa only [beforeActionTrace, List.append_assoc] using first.append (second.append (third.append fourth))
  · rw [scanWake, mem, same, pointer, stateReg, wake, initial, choose_initial_reference, startValue]
    rfl

end Discv5.Wakeup.ARM64
