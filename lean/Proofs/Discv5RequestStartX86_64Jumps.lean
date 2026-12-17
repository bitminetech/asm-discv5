import Proofs.Discv5RequestStartX86_64Prepare
import Proofs.Discv5ENREndpointX86_64Steps

namespace Discv5.RequestStart.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)
open Discv5.Bucket.X86_64 (offset_in writeN_outside call_effect)

set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

theorem clear_jump {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 24 s)
    (valid : canonical (childPC initial.rip .zero) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 24,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 25)).setRip (childPC initial.rip .zero)) :=
  atCall.call (j := 25) entry .zero (-10660) rfl rfl rfl valid

theorem node_jump {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 28 s)
    (valid : canonical (childPC initial.rip .copy) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 28,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 29)).setRip (childPC initial.rip .copy)) :=
  atCall.call (j := 29) entry .copy (-10692) rfl rfl rfl valid

theorem message_jump {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 51 s)
    (valid : canonical (childPC initial.rip .message) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 51,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 52)).setRip (childPC initial.rip .message)) :=
  atCall.call (j := 52) entry .message (-402) rfl rfl rfl valid

theorem send_jump {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 55 s)
    (valid : canonical (childPC initial.rip .send) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 55,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 56)).setRip (childPC initial.rip .send)) :=
  atCall.call (j := 56) entry .send (-1537) rfl rfl rfl valid

theorem nonce_jump {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 59 s)
    (valid : canonical (childPC initial.rip .copy) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 59,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 60)).setRip (childPC initial.rip .copy)) :=
  atCall.call (j := 60) entry .copy (-10834) rfl rfl rfl valid

end Discv5.RequestStart.X86_64
