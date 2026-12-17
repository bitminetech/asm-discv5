import Proofs.Discv5LookupStartX86_64Member

namespace Discv5.LookupStart.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000


def activateTrace (base q : Address) : List Access :=
  [writeEvent base 29 (q+32)]

def activate (base q : Address) (s : Cpu) :=
  putWord s (sitePC base 30) (q+32) 1

theorem activate_run {initial s : Cpu} {q : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 29 s) (arg : s.regs.rbp = q)
    (sep : ∀ z < 8, ¬(callerCode initial).Contains ((q+32) + BitVec.ofNat 64 z)) :
    Replay initial.rip (continuation initial) s (activateTrace initial.rip q) (activate initial.rip q s) ∧
      Cursor initial 30 (activate initial.rip q s) := by
  exact cur.store (j := 30) entry .rbp 32 (q+32) 1 8
    (congrArg (fun y => y+32) arg) (.inl rfl) rfl sep

end Discv5.LookupStart.X86_64
