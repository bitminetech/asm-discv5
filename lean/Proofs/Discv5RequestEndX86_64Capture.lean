import Proofs.Discv5RequestEndX86_64Select

namespace Discv5.RequestEnd.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

theorem capture_run {initial s : Cpu} (entry : SaveEntry initial) (cur : Cursor initial 19 s) :
    let t := movePC s .r13 s.regs.rax (sitePC initial.rip 20)
    Replay initial.rip (continuation initial) s [event initial.rip 19] t ∧ Cursor initial 20 t :=
  cur.moveAt (j := 20) entry .r13 .rax 3 rfl rfl

end Discv5.RequestEnd.X86_64
