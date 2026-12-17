import Proofs.Discv5LookupStartX86_64Prepare
import Proofs.Discv5ENREndpointX86_64Steps

namespace Discv5.LookupStart.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)
open Discv5.Bucket.X86_64 (offset_in writeN_outside call_effect)

set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

theorem emit_done_jump {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 20 s)
    (valid : canonical (childPC initial.rip .emit_done) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 20,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 21)).setRip (childPC initial.rip .emit_done)) :=
  atCall.call (j := 21) entry .emit_done (-1653) rfl rfl rfl valid

theorem zero_jump {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 24 s)
    (valid : canonical (childPC initial.rip .zero) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 24,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 25)).setRip (childPC initial.rip .zero)) :=
  atCall.call (j := 25) entry .zero (-11972) rfl rfl rfl valid

theorem copy_jump {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 28 s)
    (valid : canonical (childPC initial.rip .copy) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 28,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 29)).setRip (childPC initial.rip .copy)) :=
  atCall.call (j := 29) entry .copy (-12004) rfl rfl rfl valid

theorem candidate_insert_jump {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 38 s)
    (valid : canonical (childPC initial.rip .candidate_insert) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 38,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 39)).setRip (childPC initial.rip .candidate_insert)) :=
  atCall.call (j := 39) entry .candidate_insert (-786) rfl rfl rfl valid

theorem lookup_advance_jump {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 44 s)
    (valid : canonical (childPC initial.rip .lookup_advance) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 44,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 45)).setRip (childPC initial.rip .lookup_advance)) :=
  atCall.call (j := 45) entry .lookup_advance (-425) rfl rfl rfl valid

end Discv5.LookupStart.X86_64
