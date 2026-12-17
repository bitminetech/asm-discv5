import Proofs.Discv5TimersX86_64Prepare
import Proofs.Discv5ENREndpointX86_64Steps

namespace Discv5.Timers.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)
open Discv5.Bucket.X86_64 (offset_in writeN_outside call_effect)

set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

theorem request_end_jump {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 21 s)
    (valid : canonical (childPC initial.rip .request_end) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 21,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 22)).setRip (childPC initial.rip .request_end)) :=
  atCall.call (j := 22) entry .request_end (-6140) rfl rfl rfl valid

theorem request_start_jump {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 54 s)
    (valid : canonical (childPC initial.rip .request_start) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 54,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 55)).setRip (childPC initial.rip .request_start)) :=
  atCall.call (j := 55) entry .request_start (-6546) rfl rfl rfl valid

theorem lookup_start_jump {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 70 s)
    (valid : canonical (childPC initial.rip .lookup_start) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 70,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 71)).setRip (childPC initial.rip .lookup_start)) :=
  atCall.call (j := 71) entry .lookup_start (-5302) rfl rfl rfl valid

theorem lookup_advance_jump {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 75 s)
    (valid : canonical (childPC initial.rip .lookup_advance) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 75,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 76)).setRip (childPC initial.rip .lookup_advance)) :=
  atCall.call (j := 76) entry .lookup_advance (-5582) rfl rfl rfl valid

end Discv5.Timers.X86_64
