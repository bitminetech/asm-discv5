import Proofs.Discv5TimersARM64Prepare
import Proofs.Discv5BucketARM64Execute

namespace Discv5.Timers.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation read32_agrees offset_in write64_bytes)
open Discv5.Copy.ARM64 (writeBytes_outside writeBytes_allPerm)

set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

theorem request_end_jump {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 26 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 26]
      ((s.writeReg64 .lr (sitePC initial.pc 27)).setPC (childPC initial.pc .request_end)) :=
  atCall.call (j := 27) entry .request_end (-7064) rfl rfl rfl

theorem request_start_jump {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 60 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 60]
      ((s.writeReg64 .lr (sitePC initial.pc 61)).setPC (childPC initial.pc .request_start)) :=
  atCall.call (j := 61) entry .request_start (-7488) rfl rfl rfl

theorem lookup_start_jump {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 79 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 79]
      ((s.writeReg64 .lr (sitePC initial.pc 80)).setPC (childPC initial.pc .lookup_start)) :=
  atCall.call (j := 80) entry .lookup_start (-5980) rfl rfl rfl

theorem lookup_advance_jump {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 88 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 88]
      ((s.writeReg64 .lr (sitePC initial.pc 89)).setPC (childPC initial.pc .lookup_advance)) :=
  atCall.call (j := 89) entry .lookup_advance (-6336) rfl rfl rfl

end Discv5.Timers.ARM64
