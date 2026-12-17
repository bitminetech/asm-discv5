import ImportedProofs.Discv5Timers.Stride
import ImportedProofs.Discv5Timers.X86_64Decisions
import Proofs.Discv5TimersX86_64Segments
import Proofs.Discv5TimersX86_64Calls

namespace Discv5.Timers.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 3800000

theorem request_iteration {initial s : Cpu} {j : Nat} {table : Word}
    (entry : SaveEntry initial) (cur : Cursor initial 22 s)
    (lt : j < 32) (ptr : s.regs.rbp = entryAt table 152 j)
    (count : s.regs.r12 = remaining 32 j)
    (valid : canonical (sitePC initial.rip 12) = true) :
    let t := requestLoopState initial.rip (remaining 32 j) s
    Replay initial.rip (continuation initial) s (requestLoopTrace initial.rip) t ∧
      Cursor initial (position (requestPoint (j+1))) t ∧
      t.regs.rbp = entryAt table 152 (j+1) ∧
      t.regs.r12 = remaining 32 (j+1) ∧ t.mem = s.mem := by
  obtain ⟨run,c⟩ := requestLoop_run entry cur count valid
  rw [← request_next lt]
  refine ⟨run,c,?_,?_,rfl⟩
  · change s.regs.rbp + 152#64 = _
    rw [ptr]
    exact entry_step _ _ _
  · change s.regs.r12 - 1#64 = _
    rw [count]
    exact remaining_step lt

theorem peer_iteration {initial s : Cpu} {j : Nat} {table : Word}
    (entry : SaveEntry initial) (cur : Cursor initial 44 s)
    (lt : j < NodeFind.slotCount) (ptr : s.regs.rbp = entryAt table 448 j)
    (count : s.regs.r12 = remaining NodeFind.slotCount j)
    (valid : canonical (sitePC initial.rip 32) = true) :
    let t := peerLoopState initial.rip (remaining NodeFind.slotCount j) s
    Replay initial.rip (continuation initial) s (peerLoopTrace initial.rip) t ∧
      Cursor initial (position (peerPoint (j+1))) t ∧
      t.regs.rbp = entryAt table 448 (j+1) ∧
      t.regs.r12 = remaining NodeFind.slotCount (j+1) ∧ t.mem = s.mem := by
  obtain ⟨run,c⟩ := peerLoop_run entry cur count valid
  rw [← peer_next lt]
  refine ⟨run,c,?_,?_,rfl⟩
  · change s.regs.rbp + 448#64 = _
    rw [ptr]
    exact entry_step _ _ _
  · change s.regs.r12 - 1#64 = _
    rw [count]
    exact remaining_step lt

theorem lookup_iteration {initial s : Cpu} {j : Nat} {table : Word}
    (entry : SaveEntry initial) (cur : Cursor initial 76 s)
    (lt : j < 4) (ptr : s.regs.rbp = entryAt table 1848 j)
    (count : s.regs.r12 = remaining 4 j)
    (valid : canonical (sitePC initial.rip 73) = true) :
    let t := lookupLoopState initial.rip (remaining 4 j) s
    Replay initial.rip (continuation initial) s (lookupLoopTrace initial.rip) t ∧
      Cursor initial (position (lookupPoint (j+1))) t ∧
      t.regs.rbp = entryAt table 1848 (j+1) ∧
      t.regs.r12 = remaining 4 (j+1) ∧ t.mem = s.mem := by
  obtain ⟨run,c⟩ := lookupLoop_run entry cur count valid
  rw [← lookup_next lt]
  refine ⟨run,c,?_,?_,rfl⟩
  · change s.regs.rbp + 1848#64 = _
    rw [ptr]
    exact entry_step _ _ _
  · change s.regs.r12 - 1#64 = _
    rw [count]
    exact remaining_step lt

end Discv5.Timers.X86_64
