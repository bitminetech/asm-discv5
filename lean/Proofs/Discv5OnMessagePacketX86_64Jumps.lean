import Proofs.Discv5OnMessagePacketX86_64Unique
import Proofs.Discv5ENREndpointX86_64Steps

namespace Discv5.OnMessagePacket.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)
open Discv5.Bucket.X86_64 (offset_in writeN_outside call_effect)

set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

theorem session_find_jump {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 12 s)
    (valid : canonical (childPC initial.rip .session_find) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 12,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 13)).setRip (childPC initial.rip .session_find)) :=
  atCall.call (j := 13) entry .session_find (-8023) rfl rfl rfl valid

theorem message_decrypt_jump {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 20 s)
    (valid : canonical (childPC initial.rip .message_decrypt) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 20,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 21)).setRip (childPC initial.rip .message_decrypt)) :=
  atCall.call (j := 21) entry .message_decrypt (-11502) rfl rfl rfl valid

theorem handle_message_jump {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 27 s)
    (valid : canonical (childPC initial.rip .handle_message) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 27,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 28)).setRip (childPC initial.rip .handle_message)) :=
  atCall.call (j := 28) entry .handle_message (-2679) rfl rfl rfl valid

theorem probe_jump {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 33 s)
    (valid : canonical (childPC initial.rip .challenge_find) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 33,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 34)).setRip (childPC initial.rip .challenge_find)) :=
  atCall.call (j := 34) entry .challenge_find (-7769) rfl rfl rfl valid

theorem allocate_jump {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 41 s)
    (valid : canonical (childPC initial.rip .challenge_find) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 41,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 42)).setRip (childPC initial.rip .challenge_find)) :=
  atCall.call (j := 42) entry .challenge_find (-7796) rfl rfl rfl valid

theorem challenge_new_jump {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 45 s)
    (valid : canonical (childPC initial.rip .challenge_new) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 45,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 46)).setRip (childPC initial.rip .challenge_new)) :=
  atCall.call (j := 46) entry .challenge_new (-5330) rfl rfl rfl valid

theorem send_whoareyou_jump {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 48 s)
    (valid : canonical (childPC initial.rip .send_whoareyou) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 48,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 49)).setRip (childPC initial.rip .send_whoareyou)) :=
  atCall.call (j := 49) entry .send_whoareyou (-5117) rfl rfl rfl valid

end Discv5.OnMessagePacket.X86_64
