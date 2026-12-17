import Proofs.Discv5OnPongARM64Prepare
import Proofs.Discv5BucketARM64Execute

namespace Discv5.OnPong.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation read32_agrees offset_in write64_bytes)
open Discv5.Copy.ARM64 (writeBytes_outside writeBytes_allPerm)

set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

theorem msg_field_jump {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 12 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 12]
      ((s.writeReg64 .lr (sitePC initial.pc 13)).setPC (childPC initial.pc .msg_field)) :=
  atCall.call (j := 13) entry .msg_field (-1008) rfl rfl rfl

theorem item_uint_jump {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 15 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 15]
      ((s.writeReg64 .lr (sitePC initial.pc 16)).setPC (childPC initial.pc .item_uint)) :=
  atCall.call (j := 16) entry .item_uint (-940) rfl rfl rfl

theorem load_be_jump {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 20 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 20]
      ((s.writeReg64 .lr (sitePC initial.pc 21)).setPC (childPC initial.pc .load_be)) :=
  atCall.call (j := 21) entry .load_be (-13632) rfl rfl rfl

theorem request_match_jump {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 25 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 25]
      ((s.writeReg64 .lr (sitePC initial.pc 26)).setPC (childPC initial.pc .request_match)) :=
  atCall.call (j := 26) entry .request_match (-6244) rfl rfl rfl

theorem msg_field_jump_4 {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 30 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 30]
      ((s.writeReg64 .lr (sitePC initial.pc 31)).setPC (childPC initial.pc .msg_field)) :=
  atCall.call (j := 31) entry .msg_field (-1080) rfl rfl rfl

theorem msg_field_jump_5 {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 43 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 43]
      ((s.writeReg64 .lr (sitePC initial.pc 44)).setPC (childPC initial.pc .msg_field)) :=
  atCall.call (j := 44) entry .msg_field (-1132) rfl rfl rfl

theorem item_uint_jump_6 {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 46 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 46]
      ((s.writeReg64 .lr (sitePC initial.pc 47)).setPC (childPC initial.pc .item_uint)) :=
  atCall.call (j := 47) entry .item_uint (-1064) rfl rfl rfl

theorem action_jump {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 54 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 54]
      ((s.writeReg64 .lr (sitePC initial.pc 55)).setPC (childPC initial.pc .action)) :=
  atCall.call (j := 55) entry .action (-7608) rfl rfl rfl

theorem copy_jump {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 69 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 69]
      ((s.writeReg64 .lr (sitePC initial.pc 70)).setPC (childPC initial.pc .copy)) :=
  atCall.call (j := 70) entry .copy (-14036) rfl rfl rfl

theorem copy_jump_9 {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 73 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 73]
      ((s.writeReg64 .lr (sitePC initial.pc 74)).setPC (childPC initial.pc .copy)) :=
  atCall.call (j := 74) entry .copy (-14052) rfl rfl rfl

theorem request_end_jump {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 77 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 77]
      ((s.writeReg64 .lr (sitePC initial.pc 78)).setPC (childPC initial.pc .request_end)) :=
  atCall.call (j := 78) entry .request_end (-2804) rfl rfl rfl

theorem node_find_jump {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 80 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 80]
      ((s.writeReg64 .lr (sitePC initial.pc 81)).setPC (childPC initial.pc .node_find)) :=
  atCall.call (j := 81) entry .node_find (-6176) rfl rfl rfl

theorem request_start_jump {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 91 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 91]
      ((s.writeReg64 .lr (sitePC initial.pc 92)).setPC (childPC initial.pc .request_start)) :=
  atCall.call (j := 92) entry .request_start (-3148) rfl rfl rfl

end Discv5.OnPong.ARM64
