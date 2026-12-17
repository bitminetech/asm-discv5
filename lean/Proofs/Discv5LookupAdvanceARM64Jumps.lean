import Proofs.Discv5LookupAdvanceARM64Prepare
import Proofs.Discv5BucketARM64Execute

namespace Discv5.LookupAdvance.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation read32_agrees offset_in write64_bytes)
open Discv5.Copy.ARM64 (writeBytes_outside writeBytes_allPerm)

set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

theorem lookup_distances_jump {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 48 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 48]
      ((s.writeReg64 .lr (sitePC initial.pc 49)).setPC (childPC initial.pc .lookup_distances)) :=
  atCall.call (j := 49) entry .lookup_distances (-352) rfl rfl rfl

theorem request_start_jump {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 55 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 55]
      ((s.writeReg64 .lr (sitePC initial.pc 56)).setPC (childPC initial.pc .request_start)) :=
  atCall.call (j := 56) entry .request_start (-1484) rfl rfl rfl

theorem emit_done_jump {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 70 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 70]
      ((s.writeReg64 .lr (sitePC initial.pc 71)).setPC (childPC initial.pc .emit_done)) :=
  atCall.call (j := 71) entry .emit_done (-1880) rfl rfl rfl

end Discv5.LookupAdvance.ARM64
