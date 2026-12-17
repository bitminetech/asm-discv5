import Proofs.Discv5OnNodesX86_64Prepare
import Proofs.Discv5ENREndpointX86_64Steps

namespace Discv5.OnNodes.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)
open Discv5.Bucket.X86_64 (offset_in writeN_outside call_effect)

set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

theorem msg_field_jump {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 11 s)
    (valid : canonical (childPC initial.rip .msg_field) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 11,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 12)).setRip (childPC initial.rip .msg_field)) :=
  atCall.call (j := 12) entry .msg_field (-2358) rfl rfl rfl valid

theorem item_uint_jump {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 14 s)
    (valid : canonical (childPC initial.rip .item_uint) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 14,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 15)).setRip (childPC initial.rip .item_uint)) :=
  atCall.call (j := 15) entry .item_uint (-2305) rfl rfl rfl valid

theorem msg_field_jump_2 {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 20 s)
    (valid : canonical (childPC initial.rip .msg_field) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 20,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 21)).setRip (childPC initial.rip .msg_field)) :=
  atCall.call (j := 21) entry .msg_field (-2395) rfl rfl rfl valid

theorem load_be_jump {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 28 s)
    (valid : canonical (childPC initial.rip .load_be) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 28,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 29)).setRip (childPC initial.rip .load_be)) :=
  atCall.call (j := 29) entry .load_be (-14385) rfl rfl rfl valid

theorem request_match_jump {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 33 s)
    (valid : canonical (childPC initial.rip .request_match) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 33,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 34)).setRip (childPC initial.rip .request_match)) :=
  atCall.call (j := 34) entry .request_match (-7032) rfl rfl rfl valid

theorem nodes_record_jump {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 64 s)
    (valid : canonical (childPC initial.rip .nodes_record) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 64,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 65)).setRip (childPC initial.rip .nodes_record)) :=
  atCall.call (j := 65) entry .nodes_record (-706) rfl rfl rfl valid

theorem request_end_jump {initial s : Cpu} (entry : SaveEntry initial) (atCall : Cursor initial 85 s)
    (valid : canonical (childPC initial.rip .request_end) = true) :
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip 85,5,none,some (s.regs.rsp-8,8)⟩]
      ((s.push .q (sitePC initial.rip 86)).setRip (childPC initial.rip .request_end)) :=
  atCall.call (j := 86) entry .request_end (-3892) rfl rfl rfl valid

end Discv5.OnNodes.X86_64
