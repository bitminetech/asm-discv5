import ImportedProofs.Discv5OnHandshake.ARM64Unique
import Proofs.Discv5BucketARM64Execute

namespace Discv5.OnHandshake.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation read32_agrees offset_in write64_bytes)
open Discv5.Copy.ARM64 (writeBytes_outside writeBytes_allPerm)

set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

theorem challenge_find_jump {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 13 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 13]
      ((s.writeReg64 .lr (sitePC initial.pc 14)).setPC (childPC initial.pc .challenge_find)) :=
  atCall.call (j := 14) entry .challenge_find (-9844) rfl rfl rfl

theorem enr_decode_jump {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 26 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 26]
      ((s.writeReg64 .lr (sitePC initial.pc 27)).setPC (childPC initial.pc .enr_decode)) :=
  atCall.call (j := 27) entry .enr_decode (-16040) rfl rfl rfl

theorem equal_jump {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 32 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 32]
      ((s.writeReg64 .lr (sitePC initial.pc 33)).setPC (childPC initial.pc .equal)) :=
  atCall.call (j := 33) entry .equal (-17024) rfl rfl rfl

theorem node_find_jump {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 40 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 40]
      ((s.writeReg64 .lr (sitePC initial.pc 41)).setPC (childPC initial.pc .node_find)) :=
  atCall.call (j := 41) entry .node_find (-9248) rfl rfl rfl

theorem id_verify_jump {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 49 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 49]
      ((s.writeReg64 .lr (sitePC initial.pc 50)).setPC (childPC initial.pc .id_verify)) :=
  atCall.call (j := 50) entry .id_verify (-12276) rfl rfl rfl

theorem first_copy_jump {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 60 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 60]
      ((s.writeReg64 .lr (sitePC initial.pc 61)).setPC (childPC initial.pc .copy)) :=
  atCall.call (j := 61) entry .copy (-17232) rfl rfl rfl

theorem second_copy_jump {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 63 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 63]
      ((s.writeReg64 .lr (sitePC initial.pc 64)).setPC (childPC initial.pc .copy)) :=
  atCall.call (j := 64) entry .copy (-17244) rfl rfl rfl

theorem derive_keys_jump {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 71 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 71]
      ((s.writeReg64 .lr (sitePC initial.pc 72)).setPC (childPC initial.pc .derive_keys)) :=
  atCall.call (j := 72) entry .derive_keys (-12924) rfl rfl rfl

theorem message_decrypt_jump {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 80 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 80]
      ((s.writeReg64 .lr (sitePC initial.pc 81)).setPC (childPC initial.pc .message_decrypt)) :=
  atCall.call (j := 81) entry .message_decrypt (-13872) rfl rfl rfl

theorem session_put_jump {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 89 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 89]
      ((s.writeReg64 .lr (sitePC initial.pc 90)).setPC (childPC initial.pc .session_put)) :=
  atCall.call (j := 90) entry .session_put (-10388) rfl rfl rfl

theorem node_add_jump {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 96 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 96]
      ((s.writeReg64 .lr (sitePC initial.pc 97)).setPC (childPC initial.pc .node_add)) :=
  atCall.call (j := 97) entry .node_add (-8608) rfl rfl rfl

theorem handle_message_jump {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 98 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 98]
      ((s.writeReg64 .lr (sitePC initial.pc 99)).setPC (childPC initial.pc .handle_message)) :=
  atCall.call (j := 99) entry .handle_message (-4408) rfl rfl rfl

end Discv5.OnHandshake.ARM64
