import Proofs.Discv5RequestEndARM64Prepare
import Proofs.Discv5BucketARM64Execute

namespace Discv5.RequestEnd.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation read32_agrees offset_in write64_bytes)
open Discv5.Copy.ARM64 (writeBytes_outside writeBytes_allPerm)

set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

theorem node_find_jump {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 16 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 16]
      ((s.writeReg64 .lr (sitePC initial.pc 17)).setPC (childPC initial.pc .node_find)) :=
  atCall.call (j := 17) entry .node_find (-3424) rfl rfl rfl

theorem node_remove_jump {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 36 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 36]
      ((s.writeReg64 .lr (sitePC initial.pc 37)).setPC (childPC initial.pc .node_remove)) :=
  atCall.call (j := 37) entry .node_remove (-2192) rfl rfl rfl

theorem candidate_find_jump {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 54 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 54]
      ((s.writeReg64 .lr (sitePC initial.pc 55)).setPC (childPC initial.pc .candidate_find)) :=
  atCall.call (j := 55) entry .candidate_find (72) rfl rfl rfl

theorem lookup_advance_jump {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 63 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 63]
      ((s.writeReg64 .lr (sitePC initial.pc 64)).setPC (childPC initial.pc .lookup_advance)) :=
  atCall.call (j := 64) entry .lookup_advance (724) rfl rfl rfl

end Discv5.RequestEnd.ARM64
