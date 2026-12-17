import Proofs.Discv5OnNodesARM64Prepare
import Proofs.Discv5BucketARM64Execute

namespace Discv5.OnNodes.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation read32_agrees offset_in write64_bytes)
open Discv5.Copy.ARM64 (writeBytes_outside writeBytes_allPerm)

set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

theorem msg_field_jump {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 12 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 12]
      ((s.writeReg64 .lr (sitePC initial.pc 13)).setPC (childPC initial.pc .msg_field)) :=
  atCall.call (j := 13) entry .msg_field (-2720) rfl rfl rfl

theorem item_uint_jump {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 15 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 15]
      ((s.writeReg64 .lr (sitePC initial.pc 16)).setPC (childPC initial.pc .item_uint)) :=
  atCall.call (j := 16) entry .item_uint (-2652) rfl rfl rfl

theorem msg_field_jump_2 {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 20 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 20]
      ((s.writeReg64 .lr (sitePC initial.pc 21)).setPC (childPC initial.pc .msg_field)) :=
  atCall.call (j := 21) entry .msg_field (-2752) rfl rfl rfl

theorem load_be_jump {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 28 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 28]
      ((s.writeReg64 .lr (sitePC initial.pc 29)).setPC (childPC initial.pc .load_be)) :=
  atCall.call (j := 29) entry .load_be (-15376) rfl rfl rfl

theorem request_match_jump {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 33 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 33]
      ((s.writeReg64 .lr (sitePC initial.pc 34)).setPC (childPC initial.pc .request_match)) :=
  atCall.call (j := 34) entry .request_match (-7988) rfl rfl rfl

theorem nodes_record_jump {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 87 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 87]
      ((s.writeReg64 .lr (sitePC initial.pc 88)).setPC (childPC initial.pc .nodes_record)) :=
  atCall.call (j := 88) entry .nodes_record (-828) rfl rfl rfl

theorem request_end_jump {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 106 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 106]
      ((s.writeReg64 .lr (sitePC initial.pc 107)).setPC (childPC initial.pc .request_end)) :=
  atCall.call (j := 107) entry .request_end (-4632) rfl rfl rfl

end Discv5.OnNodes.ARM64
