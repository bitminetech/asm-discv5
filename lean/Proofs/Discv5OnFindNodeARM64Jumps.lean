import Proofs.Discv5OnFindNodeARM64Prepare
import Proofs.Discv5BucketARM64Execute

namespace Discv5.OnFindNode.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation read32_agrees offset_in write64_bytes)
open Discv5.Copy.ARM64 (writeBytes_outside writeBytes_allPerm)

set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

theorem msg_field_jump {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 9 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 9]
      ((s.writeReg64 .lr (sitePC initial.pc 10)).setPC (childPC initial.pc .msg_field)) :=
  atCall.call (j := 10) entry .msg_field (-1796) rfl rfl rfl

theorem item_uint_jump {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 31 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 31]
      ((s.writeReg64 .lr (sitePC initial.pc 32)).setPC (childPC initial.pc .item_uint)) :=
  atCall.call (j := 32) entry .item_uint (-1804) rfl rfl rfl

theorem log_distance_jump {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 80 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 80]
      ((s.writeReg64 .lr (sitePC initial.pc 81)).setPC (childPC initial.pc .log_distance)) :=
  atCall.call (j := 81) entry .log_distance (-14736) rfl rfl rfl

theorem nodes_pack_jump {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 95 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 95]
      ((s.writeReg64 .lr (sitePC initial.pc 96)).setPC (childPC initial.pc .nodes_pack)) :=
  atCall.call (j := 96) entry .nodes_pack (-572) rfl rfl rfl

theorem nodes_pack_jump_4 {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 100 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 100]
      ((s.writeReg64 .lr (sitePC initial.pc 101)).setPC (childPC initial.pc .nodes_pack)) :=
  atCall.call (j := 101) entry .nodes_pack (-592) rfl rfl rfl

end Discv5.OnFindNode.ARM64
