import Proofs.Discv5LookupStartARM64Prepare
import Proofs.Discv5BucketARM64Execute

namespace Discv5.LookupStart.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation read32_agrees offset_in write64_bytes)
open Discv5.Copy.ARM64 (writeBytes_outside writeBytes_allPerm)

set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

theorem emit_done_jump {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 24 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 24]
      ((s.writeReg64 .lr (sitePC initial.pc 25)).setPC (childPC initial.pc .emit_done)) :=
  atCall.call (j := 25) entry .emit_done (-2016) rfl rfl rfl

theorem zero_jump {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 28 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 28]
      ((s.writeReg64 .lr (sitePC initial.pc 29)).setPC (childPC initial.pc .zero)) :=
  atCall.call (j := 29) entry .zero (-12624) rfl rfl rfl

theorem copy_jump {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 32 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 32]
      ((s.writeReg64 .lr (sitePC initial.pc 33)).setPC (childPC initial.pc .copy)) :=
  atCall.call (j := 33) entry .copy (-12688) rfl rfl rfl

theorem candidate_insert_jump {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 44 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 44]
      ((s.writeReg64 .lr (sitePC initial.pc 45)).setPC (childPC initial.pc .candidate_insert)) :=
  atCall.call (j := 45) entry .candidate_insert (-960) rfl rfl rfl

theorem lookup_advance_jump {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 50 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 50]
      ((s.writeReg64 .lr (sitePC initial.pc 51)).setPC (childPC initial.pc .lookup_advance)) :=
  atCall.call (j := 51) entry .lookup_advance (-520) rfl rfl rfl

end Discv5.LookupStart.ARM64
