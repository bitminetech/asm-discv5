import Proofs.Discv5OnMessagePacketARM64Unique
import Proofs.Discv5BucketARM64Execute

namespace Discv5.OnMessagePacket.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation read32_agrees offset_in write64_bytes)
open Discv5.Copy.ARM64 (writeBytes_outside writeBytes_allPerm)

set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

theorem session_find_jump {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 12 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 12]
      ((s.writeReg64 .lr (sitePC initial.pc 13)).setPC (childPC initial.pc .session_find)) :=
  atCall.call (j := 13) entry .session_find (-9216) rfl rfl rfl

theorem message_decrypt_jump {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 21 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 21]
      ((s.writeReg64 .lr (sitePC initial.pc 22)).setPC (childPC initial.pc .message_decrypt)) :=
  atCall.call (j := 22) entry .message_decrypt (-12596) rfl rfl rfl

theorem handle_message_jump {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 27 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 27]
      ((s.writeReg64 .lr (sitePC initial.pc 28)).setPC (childPC initial.pc .handle_message)) :=
  atCall.call (j := 28) entry .handle_message (-3084) rfl rfl rfl

theorem probe_jump {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 33 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 33]
      ((s.writeReg64 .lr (sitePC initial.pc 34)).setPC (childPC initial.pc .challenge_find)) :=
  atCall.call (j := 34) entry .challenge_find (-8884) rfl rfl rfl

theorem allocate_jump {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 40 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 40]
      ((s.writeReg64 .lr (sitePC initial.pc 41)).setPC (childPC initial.pc .challenge_find)) :=
  atCall.call (j := 41) entry .challenge_find (-8912) rfl rfl rfl

theorem challenge_new_jump {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 44 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 44]
      ((s.writeReg64 .lr (sitePC initial.pc 45)).setPC (childPC initial.pc .challenge_new)) :=
  atCall.call (j := 45) entry .challenge_new (-6240) rfl rfl rfl

theorem send_whoareyou_jump {initial s : State} (entry : SaveEntry initial) (atCall : Cursor initial 47 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 47]
      ((s.writeReg64 .lr (sitePC initial.pc 48)).setPC (childPC initial.pc .send_whoareyou)) :=
  atCall.call (j := 48) entry .send_whoareyou (-5996) rfl rfl rfl

end Discv5.OnMessagePacket.ARM64
