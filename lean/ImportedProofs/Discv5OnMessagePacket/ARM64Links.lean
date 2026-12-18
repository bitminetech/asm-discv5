import ImportedProofs.Discv5OnMessagePacket.ARM64Clock
import ImportedProofs.Discv5OnMessagePacket.Effects
import Equal.Discv5SessionFindARM64
import Equal.Discv5MessageDecryptARM64
import Equal.Discv5HandleMessageARM64
import Equal.Discv5ChallengeFindARM64
import Equal.Discv5ChallengeNewARM64
import Equal.Discv5SendWhoareyouARM64

namespace Discv5.OnMessagePacket.ARM64
open Discv5.Baseline

set_option maxRecDepth 38000
set_option maxHeartbeats 3000000

/-- Probe and allocation invoke the same challenge lookup. -/
structure Links : Prop where
  session : Equal SessionFind.ARM64.requirements
  decrypt : Equal MessageDecrypt.ARM64.requirements
  dispatch : Equal HandleMessage.ARM64.requirements
  scan : Equal ChallengeFind.ARM64.requirements
  create : Equal ChallengeNew.ARM64.requirements
  send : Equal SendWhoareyou.ARM64.requirements
  calls : ∀ site : Site, linkedCall site = true

theorem links : Links :=
  ⟨ARM64.discv5_session_find.equal,
   ARM64.discv5_message_decrypt.equal,
   ARM64.discv5_handle_message.equal,
   ARM64.discv5_challenge_find.equal,
   ARM64.discv5_challenge_new.equal,
   ARM64.discv5_send_whoareyou.equal,
   every_call_linked⟩

end Discv5.OnMessagePacket.ARM64
