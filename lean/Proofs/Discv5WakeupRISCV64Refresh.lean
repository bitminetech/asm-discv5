import Proofs.Discv5WakeupRISCV64Scan

namespace Discv5.Wakeup.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement)

set_option maxRecDepth 14500
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

def chooseInitial (ping refresh : Address) : Address :=
  if refresh = 0#64 then ping else if refresh < ping then refresh else ping

def refreshTrace (base refresh : Address) := [event base 9] ++
  if refresh = 0#64 then [] else Selection.events .refresh base

theorem choose_refresh {p : Placement} {initial s : Machine} {base : Address}
    (entry : FrameEntry p initial base) (cursor : Cursor p initial base 9 s)
    (ping refresh : Address) (havePing : Gpr.read s .s0 = some ping)
    (haveRefresh : Gpr.read s .a4 = some refresh) :
    ∃ t, Replay base (link initial) s (refreshTrace base refresh) t ∧ Cursor p initial base 15 t ∧
      Gpr.read t .s0 = some (chooseInitial ping refresh) ∧ t.mem = s.mem ∧
      ∀ reg : Gpr, reg ≠ .s0 → reg ≠ .a3 → reg ≠ .a4 → reg.read t = reg.read s := by
  by_cases zero : refresh = 0#64
  · obtain ⟨branch, done⟩ := cursor.branchAt (j:=15) entry .a4 refresh true true 22
      ((Gpr.read_prepared _ _ _ _).trans haveRefresh) rfl (by simp [zero]) (by decide +kernel)
    refine ⟨jumpTo s (sitePC base 15), ?_, done, ?_, jump_mem _ _, ?_⟩
    · simpa [refreshTrace, zero] using branch
    · simpa [chooseInitial, zero, Gpr.read_jump] using havePing
    · intro reg _ _ _
      exact Gpr.read_jump _ _ _
  · obtain ⟨branch, at10⟩ := cursor.branchAt (j:=10) entry .a4 refresh true false 22
      ((Gpr.read_prepared _ _ _ _).trans haveRefresh) rfl (by simp [zero]) (by decide +kernel)
    let a := jumpTo s (sitePC base 10)
    have current : Gpr.read a .s0 = some ping := (Gpr.read_jump _ _ _).trans havePing
    have candidate : Gpr.read a .a4 = some refresh := (Gpr.read_jump _ _ _).trans haveRefresh
    obtain ⟨t, run, done, value, memory, kept⟩ := Selection.run .refresh entry at10 ping refresh current candidate
    refine ⟨t, ?_, done, ?_, ?_, ?_⟩
    · simpa [refreshTrace, zero] using branch.append run
    · simpa [chooseInitial, zero] using value
    · exact memory.trans (jump_mem _ _)
    · intro reg old tmp cand
      exact (kept reg old tmp cand).trans (Gpr.read_jump _ _ _)

theorem choose_reference (ping refresh : Address) (requests : List Discv5.Wakeup.Request) :
    Discv5.Wakeup.earliest ping refresh requests = requests.foldl selectRequest (chooseInitial ping refresh) := by
  unfold Discv5.Wakeup.earliest chooseInitial selectRequest
  by_cases zero : refresh = 0#64 <;> simp [zero]

end Discv5.Wakeup.RISCV64
