import Proofs.Discv5RequestsResendARM64Prepare
import Proofs.Discv5BucketARM64Execute

namespace Discv5.RequestsResend.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation read32_agrees offset_in write64_bytes)
open Discv5.Copy.ARM64 (writeBytes_outside writeBytes_allPerm)

set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

theorem node_jump {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 24 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 24]
      ((s.writeReg64 .lr (sitePC initial.pc 25)).setPC (childPC initial.pc .equalBytes)) :=
  atCall.call (j := 25) entry .equalBytes (-16768) rfl rfl rfl

theorem endpoint_jump {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 29 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 29]
      ((s.writeReg64 .lr (sitePC initial.pc 30)).setPC (childPC initial.pc .equalBytes)) :=
  atCall.call (j := 30) entry .equalBytes (-16788) rfl rfl rfl

theorem message_jump {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 33 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 33]
      ((s.writeReg64 .lr (sitePC initial.pc 34)).setPC (childPC initial.pc .message)) :=
  atCall.call (j := 34) entry .message (-6148) rfl rfl rfl

theorem send_jump {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 37 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 37]
      ((s.writeReg64 .lr (sitePC initial.pc 38)).setPC (childPC initial.pc .send)) :=
  atCall.call (j := 38) entry .send (-7412) rfl rfl rfl

theorem nonce_jump {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 41 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 41]
      ((s.writeReg64 .lr (sitePC initial.pc 42)).setPC (childPC initial.pc .copy)) :=
  atCall.call (j := 42) entry .copy (-16932) rfl rfl rfl

end Discv5.RequestsResend.ARM64
