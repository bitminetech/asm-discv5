import Proofs.Discv5RequestStartARM64Prepare
import Proofs.Discv5BucketARM64Execute

namespace Discv5.RequestStart.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation read32_agrees offset_in write64_bytes)
open Discv5.Copy.ARM64 (writeBytes_outside writeBytes_allPerm)

set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

theorem clear_jump {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 28 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 28]
      ((s.writeReg64 .lr (sitePC initial.pc 29)).setPC (childPC initial.pc .zero)) :=
  atCall.call (j := 29) entry .zero (-11040) rfl rfl rfl

theorem node_jump {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 32 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 32]
      ((s.writeReg64 .lr (sitePC initial.pc 33)).setPC (childPC initial.pc .copy)) :=
  atCall.call (j := 33) entry .copy (-11104) rfl rfl rfl

theorem message_jump {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 54 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 54]
      ((s.writeReg64 .lr (sitePC initial.pc 55)).setPC (childPC initial.pc .message)) :=
  atCall.call (j := 55) entry .message (-440) rfl rfl rfl

theorem send_jump {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 58 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 58]
      ((s.writeReg64 .lr (sitePC initial.pc 59)).setPC (childPC initial.pc .send)) :=
  atCall.call (j := 59) entry .send (-1704) rfl rfl rfl

theorem nonce_jump {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 62 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 62]
      ((s.writeReg64 .lr (sitePC initial.pc 63)).setPC (childPC initial.pc .copy)) :=
  atCall.call (j := 63) entry .copy (-11224) rfl rfl rfl

end Discv5.RequestStart.ARM64
