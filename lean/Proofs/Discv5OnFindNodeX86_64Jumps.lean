import Proofs.Discv5OnFindNodeX86_64Prepare
import Proofs.Discv5ENREndpointX86_64Steps

namespace Discv5.OnFindNode.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)
open Discv5.Bucket.X86_64 (offset_in writeN_outside call_effect)

set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

theorem msg_field_jump {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 9 s)
    (valid : canonical (childPC initial.rip .msg_field) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 9,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 10)).setRip (childPC initial.rip .msg_field)) :=
  atCall.call (j := 10) entry .msg_field (-1547) rfl rfl rfl valid

theorem item_uint_jump {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 30 s)
    (valid : canonical (childPC initial.rip .item_uint) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 30,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 31)).setRip (childPC initial.rip .item_uint)) :=
  atCall.call (j := 31) entry .item_uint (-1563) rfl rfl rfl valid

theorem log_distance_jump {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 73 s)
    (valid : canonical (childPC initial.rip .log_distance) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 73,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 74)).setRip (childPC initial.rip .log_distance)) :=
  atCall.call (j := 74) entry .log_distance (-13805) rfl rfl rfl valid

theorem nodes_pack_jump {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 86 s)
    (valid : canonical (childPC initial.rip .nodes_pack) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 86,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 87)).setRip (childPC initial.rip .nodes_pack)) :=
  atCall.call (j := 87) entry .nodes_pack (-462) rfl rfl rfl valid

theorem nodes_pack_jump_4 {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 91 s)
    (valid : canonical (childPC initial.rip .nodes_pack) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 91,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 92)).setRip (childPC initial.rip .nodes_pack)) :=
  atCall.call (j := 92) entry .nodes_pack (-481) rfl rfl rfl valid

end Discv5.OnFindNode.X86_64
