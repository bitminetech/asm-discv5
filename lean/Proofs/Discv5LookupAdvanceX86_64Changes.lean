import Proofs.Discv5LookupAdvanceX86_64Limit

namespace Discv5.LookupAdvance.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000


def markPendingTrace (base q : Address) : List Access :=
  [writeEvent base 53 (q+104)]

def markPending (base q : Address) (s : Cpu) :=
  putWord s (sitePC base 54) (q+104) 1

theorem markPending_run {initial s : Cpu} {q : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 53 s) (arg : s.regs.r13 = q)
    (sep : ∀ z < 8, ¬(callerCode initial).Contains ((q+104) + BitVec.ofNat 64 z)) :
    Replay initial.rip (continuation initial) s (markPendingTrace initial.rip q) (markPending initial.rip q s) ∧
      Cursor initial 54 (markPending initial.rip q s) := by
  exact cur.store (j := 54) entry .r13 104 (q+104) 1 8
    (congrArg (fun y => y+104) arg) (.inl rfl) rfl sep

def deactivateTrace (base q : Address) : List Access :=
  [writeEvent base 62 (q+32)]

def deactivate (base q : Address) (s : Cpu) :=
  putWord s (sitePC base 63) (q+32) 0

theorem deactivate_run {initial s : Cpu} {q : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 62 s) (arg : s.regs.rbx = q)
    (sep : ∀ z < 8, ¬(callerCode initial).Contains ((q+32) + BitVec.ofNat 64 z)) :
    Replay initial.rip (continuation initial) s (deactivateTrace initial.rip q) (deactivate initial.rip q s) ∧
      Cursor initial 63 (deactivate initial.rip q s) := by
  exact cur.store (j := 63) entry .rbx 32 (q+32) 0 8
    (congrArg (fun y => y+32) arg) (.inl rfl) rfl sep

end Discv5.LookupAdvance.X86_64
