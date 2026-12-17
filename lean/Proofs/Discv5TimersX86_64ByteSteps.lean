import Proofs.Discv5TimersX86_64Segments
namespace Discv5.Timers.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def setPendingTrace (base addr : Address) : List Access := [⟨sitePC base 57,5,none,some (addr,1)⟩]

def setPendingState (base addr : Address) (val : Address) (s : Cpu) :=
  putOctet s (sitePC base 58) addr val

theorem setPending_run {initial s : Cpu} {addr : Address} {val : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 57 s) (location : s.regs.r14 + 108#64 = addr)
    (value : 1#64 = val)
    (sep : ∀ z < 1, ¬(callerCode initial).Contains (addr + BitVec.ofNat 64 z)) :
    Replay initial.rip (continuation initial) s (setPendingTrace initial.rip addr) (setPendingState initial.rip addr val s) ∧
      Cursor initial 58 (setPendingState initial.rip addr val s) := by
  exact cur.store8 (j := 58) entry .r14 108 addr val 5 location
    (Or.inl (by rw [← value]; rfl)) rfl sep

end Discv5.Timers.X86_64
