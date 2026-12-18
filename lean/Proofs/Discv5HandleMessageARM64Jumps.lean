import Proofs.Discv5HandleMessageARM64Unique
import Proofs.Discv5BucketARM64Execute

namespace Discv5.HandleMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation read32_agrees offset_in write64_bytes)
open Discv5.Copy.ARM64 (writeBytes_outside writeBytes_allPerm)

set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

theorem copy_body_jump {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 27 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 27]
      ((s.writeReg64 .lr (sitePC initial.pc 28)).setPC (childPC initial.pc .copy)) :=
  atCall.call (j := 28) entry .copy (-13084) rfl rfl rfl

theorem msg_field_jump {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 44 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 44]
      ((s.writeReg64 .lr (sitePC initial.pc 45)).setPC (childPC initial.pc .msg_field)) :=
  atCall.call (j := 45) entry .msg_field (-352) rfl rfl rfl

theorem copy_id_jump {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 61 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 61]
      ((s.writeReg64 .lr (sitePC initial.pc 62)).setPC (childPC initial.pc .copy)) :=
  atCall.call (j := 62) entry .copy (-13220) rfl rfl rfl

theorem on_ping_jump {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 65 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 65]
      ((s.writeReg64 .lr (sitePC initial.pc 66)).setPC (childPC initial.pc .on_ping)) :=
  atCall.call (j := 66) entry .on_ping (268) rfl rfl rfl

theorem on_pong_jump {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 69 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 69]
      ((s.writeReg64 .lr (sitePC initial.pc 70)).setPC (childPC initial.pc .on_pong)) :=
  atCall.call (j := 70) entry .on_pong (508) rfl rfl rfl

theorem on_findnode_jump {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 73 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 73]
      ((s.writeReg64 .lr (sitePC initial.pc 74)).setPC (childPC initial.pc .on_findnode)) :=
  atCall.call (j := 74) entry .on_findnode (1292) rfl rfl rfl

theorem on_nodes_jump {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 77 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 77]
      ((s.writeReg64 .lr (sitePC initial.pc 78)).setPC (childPC initial.pc .on_nodes)) :=
  atCall.call (j := 78) entry .on_nodes (2188) rfl rfl rfl

theorem on_talkreq_jump {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 81 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 81]
      ((s.writeReg64 .lr (sitePC initial.pc 82)).setPC (childPC initial.pc .on_talkreq)) :=
  atCall.call (j := 82) entry .on_talkreq (364) rfl rfl rfl

end Discv5.HandleMessage.ARM64
