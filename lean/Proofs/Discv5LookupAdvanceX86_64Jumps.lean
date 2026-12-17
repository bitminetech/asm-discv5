import Proofs.Discv5LookupAdvanceX86_64Prepare
import Proofs.Discv5ENREndpointX86_64Steps

namespace Discv5.LookupAdvance.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)
open Discv5.Bucket.X86_64 (offset_in writeN_outside call_effect)

set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

theorem lookup_distances_jump {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 42 s)
    (valid : canonical (childPC initial.rip .lookup_distances) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 42,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 43)).setRip (childPC initial.rip .lookup_distances)) :=
  atCall.call (j := 43) entry .lookup_distances (-270) rfl rfl rfl valid

theorem request_start_jump {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 50 s)
    (valid : canonical (childPC initial.rip .request_start) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 50,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 51)).setRip (childPC initial.rip .request_start)) :=
  atCall.call (j := 51) entry .request_start (-1230) rfl rfl rfl valid

theorem emit_done_jump {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 66 s)
    (valid : canonical (childPC initial.rip .emit_done) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 66,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 67)).setRip (childPC initial.rip .emit_done)) :=
  atCall.call (j := 67) entry .emit_done (-1559) rfl rfl rfl valid

end Discv5.LookupAdvance.X86_64
