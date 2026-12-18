import ImportedProofs.Discv5OnHandshake.X86_64Unique
import Proofs.Discv5ENREndpointX86_64Steps

namespace Discv5.OnHandshake.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)
open Discv5.Bucket.X86_64 (offset_in writeN_outside call_effect)

set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

theorem challenge_find_jump {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 13 s)
    (valid : canonical (childPC initial.rip .challenge_find) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 13,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 14)).setRip (childPC initial.rip .challenge_find)) :=
  atCall.call (j := 14) entry .challenge_find (-8682) rfl rfl rfl valid

theorem enr_decode_jump {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 24 s)
    (valid : canonical (childPC initial.rip .enr_decode) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 24,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 25)).setRip (childPC initial.rip .enr_decode)) :=
  atCall.call (j := 25) entry .enr_decode (-14948) rfl rfl rfl valid

theorem equal_jump {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 30 s)
    (valid : canonical (childPC initial.rip .equal) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 30,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 31)).setRip (childPC initial.rip .equal)) :=
  atCall.call (j := 31) entry .equal (-15905) rfl rfl rfl valid

theorem node_find_jump {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 38 s)
    (valid : canonical (childPC initial.rip .node_find) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 38,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 39)).setRip (childPC initial.rip .node_find)) :=
  atCall.call (j := 39) entry .node_find (-8244) rfl rfl rfl valid

theorem id_verify_jump {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 47 s)
    (valid : canonical (childPC initial.rip .id_verify) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 47,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 48)).setRip (childPC initial.rip .id_verify)) :=
  atCall.call (j := 48) entry .id_verify (-10976) rfl rfl rfl valid

theorem first_copy_jump {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 55 s)
    (valid : canonical (childPC initial.rip .copy) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 55,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 56)).setRip (childPC initial.rip .copy)) :=
  atCall.call (j := 56) entry .copy (-16059) rfl rfl rfl valid

theorem second_copy_jump {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 59 s)
    (valid : canonical (childPC initial.rip .copy) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 59,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 60)).setRip (childPC initial.rip .copy)) :=
  atCall.call (j := 60) entry .copy (-16077) rfl rfl rfl valid

theorem derive_keys_jump {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 65 s)
    (valid : canonical (childPC initial.rip .derive_keys) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 65,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 66)).setRip (childPC initial.rip .derive_keys)) :=
  atCall.call (j := 66) entry .derive_keys (-11711) rfl rfl rfl valid

theorem message_decrypt_jump {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 72 s)
    (valid : canonical (childPC initial.rip .message_decrypt) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 72,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 73)).setRip (childPC initial.rip .message_decrypt)) :=
  atCall.call (j := 73) entry .message_decrypt (-12757) rfl rfl rfl valid

theorem session_put_jump {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 80 s)
    (valid : canonical (childPC initial.rip .session_put) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 80,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 81)).setRip (childPC initial.rip .session_put)) :=
  atCall.call (j := 81) entry .session_put (-9223) rfl rfl rfl valid

theorem node_add_jump {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 87 s)
    (valid : canonical (childPC initial.rip .node_add) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 87,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 88)).setRip (childPC initial.rip .node_add)) :=
  atCall.call (j := 88) entry .node_add (-7674) rfl rfl rfl valid

theorem handle_message_jump {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 89 s)
    (valid : canonical (childPC initial.rip .handle_message) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 89,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 90)).setRip (childPC initial.rip .handle_message)) :=
  atCall.call (j := 90) entry .handle_message (-3986) rfl rfl rfl valid

end Discv5.OnHandshake.X86_64
