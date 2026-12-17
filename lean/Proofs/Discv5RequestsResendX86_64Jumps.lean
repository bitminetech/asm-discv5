import Proofs.Discv5RequestsResendX86_64Prepare
import Proofs.Discv5ENREndpointX86_64Steps

namespace Discv5.RequestsResend.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)
open Discv5.Bucket.X86_64 (offset_in writeN_outside call_effect)

set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

theorem node_jump {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 19 s)
    (valid : canonical (childPC initial.rip .equalBytes) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 19,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 20)).setRip (childPC initial.rip .equalBytes)) :=
  atCall.call (j := 20) entry .equalBytes (-15632) rfl rfl rfl valid

theorem endpoint_jump {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 25 s)
    (valid : canonical (childPC initial.rip .equalBytes) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 25,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 26)).setRip (childPC initial.rip .equalBytes)) :=
  atCall.call (j := 26) entry .equalBytes (-15655) rfl rfl rfl valid

theorem message_jump {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 30 s)
    (valid : canonical (childPC initial.rip .message) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 30,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 31)).setRip (childPC initial.rip .message)) :=
  atCall.call (j := 31) entry .message (-5303) rfl rfl rfl valid

theorem send_jump {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 34 s)
    (valid : canonical (childPC initial.rip .send) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 34,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 35)).setRip (childPC initial.rip .send)) :=
  atCall.call (j := 35) entry .send (-6438) rfl rfl rfl valid

theorem nonce_jump {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 38 s)
    (valid : canonical (childPC initial.rip .copy) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 38,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 39)).setRip (childPC initial.rip .copy)) :=
  atCall.call (j := 39) entry .copy (-15735) rfl rfl rfl valid

end Discv5.RequestsResend.X86_64
