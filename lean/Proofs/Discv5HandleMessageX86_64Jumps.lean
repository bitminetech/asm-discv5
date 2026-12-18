import Proofs.Discv5HandleMessageX86_64Unique
import Proofs.Discv5ENREndpointX86_64Steps

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)
open Discv5.Bucket.X86_64 (offset_in writeN_outside call_effect)

set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

theorem copy_body_jump {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 22 s)
    (valid : canonical (childPC initial.rip .copy) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 22,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 23)).setRip (childPC initial.rip .copy)) :=
  atCall.call (j := 23) entry .copy (-12337) rfl rfl rfl valid

theorem msg_field_jump {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 35 s)
    (valid : canonical (childPC initial.rip .msg_field) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 35,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 36)).setRip (childPC initial.rip .msg_field)) :=
  atCall.call (j := 36) entry .msg_field (-303) rfl rfl rfl valid

theorem copy_id_jump {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 50 s)
    (valid : canonical (childPC initial.rip .copy) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 50,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 51)).setRip (childPC initial.rip .copy)) :=
  atCall.call (j := 51) entry .copy (-12459) rfl rfl rfl valid

theorem on_ping_jump {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 54 s)
    (valid : canonical (childPC initial.rip .on_ping) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 54,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 55)).setRip (childPC initial.rip .on_ping)) :=
  atCall.call (j := 55) entry .on_ping (199) rfl rfl rfl valid

theorem on_pong_jump {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 58 s)
    (valid : canonical (childPC initial.rip .on_pong) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 58,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 59)).setRip (childPC initial.rip .on_pong)) :=
  atCall.call (j := 59) entry .on_pong (394) rfl rfl rfl valid

theorem on_findnode_jump {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 62 s)
    (valid : canonical (childPC initial.rip .on_findnode) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 62,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 63)).setRip (childPC initial.rip .on_findnode)) :=
  atCall.call (j := 63) entry .on_findnode (1117) rfl rfl rfl valid

theorem on_nodes_jump {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 66 s)
    (valid : canonical (childPC initial.rip .on_nodes) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 66,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 67)).setRip (childPC initial.rip .on_nodes)) :=
  atCall.call (j := 67) entry .on_nodes (1904) rfl rfl rfl valid

theorem on_talkreq_jump {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 70 s)
    (valid : canonical (childPC initial.rip .on_talkreq) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 70,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 71)).setRip (childPC initial.rip .on_talkreq)) :=
  atCall.call (j := 71) entry .on_talkreq (291) rfl rfl rfl valid

end Discv5.HandleMessage.X86_64
