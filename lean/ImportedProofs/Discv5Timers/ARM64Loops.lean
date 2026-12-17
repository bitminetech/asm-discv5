import ImportedProofs.Discv5Timers.Stride
import ImportedProofs.Discv5Timers.ARM64Decisions
import Proofs.Discv5TimersARM64Segments
import Proofs.Discv5TimersARM64Calls

namespace Discv5.Timers.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

theorem request_iteration {initial s : State} {j : Nat} {table : Word}
    (entry : SaveEntry initial) (cur : Cursor initial 27 s)
    (lt : j < 32) (ptr : s.readReg64 (.gpr 20) = entryAt table 152 j)
    (count : s.readReg64 (.gpr 21) = remaining 32 j) :
    let t := requestLoopState initial.pc (remaining 32 j) s
    Replay initial.pc (continuation initial) s (requestLoopTrace initial.pc) t ∧
      Cursor initial (position (requestPoint (j+1))) t ∧
      t.readReg64 (.gpr 20) = entryAt table 152 (j+1) ∧
      t.readReg64 (.gpr 21) = remaining 32 (j+1) ∧ t.mem = s.mem := by
  obtain ⟨run,c⟩ := requestLoop_run entry cur count
  rw [← request_next lt]
  refine ⟨run,c,?_,?_,rfl⟩
  · change s.readReg64 (.gpr 20) + 152#64 = _
    rw [ptr]
    exact entry_step _ _ _
  · exact remaining_step lt

theorem peer_iteration {initial s : State} {j : Nat} {table : Word}
    (entry : SaveEntry initial) (cur : Cursor initial 51 s)
    (lt : j < NodeFind.slotCount) (ptr : s.readReg64 (.gpr 20) = entryAt table 448 j)
    (count : s.readReg64 (.gpr 21) = remaining NodeFind.slotCount j) :
    let t := peerLoopState initial.pc (remaining NodeFind.slotCount j) s
    Replay initial.pc (continuation initial) s (peerLoopTrace initial.pc) t ∧
      Cursor initial (position (peerPoint (j+1))) t ∧
      t.readReg64 (.gpr 20) = entryAt table 448 (j+1) ∧
      t.readReg64 (.gpr 21) = remaining NodeFind.slotCount (j+1) ∧ t.mem = s.mem := by
  obtain ⟨run,c⟩ := peerLoop_run entry cur count
  rw [← peer_next lt]
  refine ⟨run,c,?_,?_,rfl⟩
  · change s.readReg64 (.gpr 20) + 448#64 = _
    rw [ptr]
    exact entry_step _ _ _
  · exact remaining_step lt

theorem lookup_iteration {initial s : State} {j : Nat} {table : Word}
    (entry : SaveEntry initial) (cur : Cursor initial 89 s)
    (lt : j < 4) (ptr : s.readReg64 (.gpr 20) = entryAt table 1848 j)
    (count : s.readReg64 (.gpr 21) = remaining 4 j) :
    let t := lookupLoopState initial.pc (remaining 4 j) s
    Replay initial.pc (continuation initial) s (lookupLoopTrace initial.pc) t ∧
      Cursor initial (position (lookupPoint (j+1))) t ∧
      t.readReg64 (.gpr 20) = entryAt table 1848 (j+1) ∧
      t.readReg64 (.gpr 21) = remaining 4 (j+1) ∧ t.mem = s.mem := by
  obtain ⟨run,c⟩ := lookupLoop_run entry cur count
  rw [← lookup_next lt]
  refine ⟨run,c,?_,?_,rfl⟩
  · change s.readReg64 (.gpr 20) + 1848#64 = _
    rw [ptr]
    exact entry_step _ _ _
  · exact remaining_step lt

end Discv5.Timers.ARM64
