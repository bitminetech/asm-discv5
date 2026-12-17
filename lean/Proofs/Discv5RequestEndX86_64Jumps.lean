import Proofs.Discv5RequestEndX86_64Prepare
import Proofs.Discv5ENREndpointX86_64Steps

namespace Discv5.RequestEnd.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)
open Discv5.Bucket.X86_64 (offset_in writeN_outside call_effect)

set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

theorem node_find_jump {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 16 s)
    (valid : canonical (childPC initial.rip .node_find) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 16,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 17)).setRip (childPC initial.rip .node_find)) :=
  atCall.call (j := 17) entry .node_find (-3185) rfl rfl rfl valid

theorem node_remove_jump {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 37 s)
    (valid : canonical (childPC initial.rip .node_remove) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 37,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 38)).setRip (childPC initial.rip .node_remove)) :=
  atCall.call (j := 38) entry .node_remove (-1987) rfl rfl rfl valid

theorem candidate_find_jump {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 49 s)
    (valid : canonical (childPC initial.rip .candidate_find) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 49,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 50)).setRip (childPC initial.rip .candidate_find)) :=
  atCall.call (j := 50) entry .candidate_find (60) rfl rfl rfl valid

theorem lookup_advance_jump {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 59 s)
    (valid : canonical (childPC initial.rip .lookup_advance) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 59,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 60)).setRip (childPC initial.rip .lookup_advance)) :=
  atCall.call (j := 60) entry .lookup_advance (567) rfl rfl rfl valid

end Discv5.RequestEnd.X86_64
