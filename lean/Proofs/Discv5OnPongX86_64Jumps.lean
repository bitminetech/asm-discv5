import Proofs.Discv5OnPongX86_64Prepare
import Proofs.Discv5ENREndpointX86_64Steps

namespace Discv5.OnPong.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)
open Discv5.Bucket.X86_64 (offset_in writeN_outside call_effect)

set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

theorem msg_field_jump {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 11 s)
    (valid : canonical (childPC initial.rip .msg_field) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 11,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 12)).setRip (childPC initial.rip .msg_field)) :=
  atCall.call (j := 12) entry .msg_field (-822) rfl rfl rfl valid

theorem item_uint_jump {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 14 s)
    (valid : canonical (childPC initial.rip .item_uint) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 14,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 15)).setRip (childPC initial.rip .item_uint)) :=
  atCall.call (j := 15) entry .item_uint (-769) rfl rfl rfl valid

theorem load_be_jump {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 20 s)
    (valid : canonical (childPC initial.rip .load_be) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 20,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 21)).setRip (childPC initial.rip .load_be)) :=
  atCall.call (j := 21) entry .load_be (-12811) rfl rfl rfl valid

theorem request_match_jump {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 25 s)
    (valid : canonical (childPC initial.rip .request_match) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 25,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 26)).setRip (childPC initial.rip .request_match)) :=
  atCall.call (j := 26) entry .request_match (-5458) rfl rfl rfl valid

theorem msg_field_jump_4 {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 31 s)
    (valid : canonical (childPC initial.rip .msg_field) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 31,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 32)).setRip (childPC initial.rip .msg_field)) :=
  atCall.call (j := 32) entry .msg_field (-907) rfl rfl rfl valid

theorem msg_field_jump_5 {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 44 s)
    (valid : canonical (childPC initial.rip .msg_field) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 44,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 45)).setRip (childPC initial.rip .msg_field)) :=
  atCall.call (j := 45) entry .msg_field (-963) rfl rfl rfl valid

theorem item_uint_jump_6 {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 47 s)
    (valid : canonical (childPC initial.rip .item_uint) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 47,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 48)).setRip (childPC initial.rip .item_uint)) :=
  atCall.call (j := 48) entry .item_uint (-910) rfl rfl rfl valid

theorem action_jump {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 56 s)
    (valid : canonical (childPC initial.rip .action) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 56,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 57)).setRip (childPC initial.rip .action)) :=
  atCall.call (j := 57) entry .action (-6625) rfl rfl rfl valid

theorem copy_jump {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 71 s)
    (valid : canonical (childPC initial.rip .copy) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 71,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 72)).setRip (childPC initial.rip .copy)) :=
  atCall.call (j := 72) entry .copy (-13170) rfl rfl rfl valid

theorem copy_jump_9 {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 75 s)
    (valid : canonical (childPC initial.rip .copy) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 75,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 76)).setRip (childPC initial.rip .copy)) :=
  atCall.call (j := 76) entry .copy (-13192) rfl rfl rfl valid

theorem request_end_jump {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 79 s)
    (valid : canonical (childPC initial.rip .request_end) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 79,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 80)).setRip (childPC initial.rip .request_end)) :=
  atCall.call (j := 80) entry .request_end (-2344) rfl rfl rfl valid

theorem node_find_jump {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 82 s)
    (valid : canonical (childPC initial.rip .node_find) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 82,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 83)).setRip (childPC initial.rip .node_find)) :=
  atCall.call (j := 83) entry .node_find (-5491) rfl rfl rfl valid

theorem request_start_jump {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 93 s)
    (valid : canonical (childPC initial.rip .request_start) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 93,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 94)).setRip (childPC initial.rip .request_start)) :=
  atCall.call (j := 94) entry .request_start (-2666) rfl rfl rfl valid

end Discv5.OnPong.X86_64
