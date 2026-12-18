import Equal.Discv5SessionFindARM64
import Equal.Discv5MessageDecryptARM64
import Equal.Discv5HandleMessageARM64
import Equal.Discv5ChallengeFindARM64
import Equal.Discv5ChallengeNewARM64
import Equal.Discv5SendWhoareyouARM64

namespace Discv5.OnMessagePacket.ARM64
open Discv5.Baseline

structure Callees : Prop where
  session : Equal Discv5.SessionFind.ARM64.requirements
  decrypt : Equal ARM64.discv5_message_decrypt.requirements
  dispatch : Equal Discv5.HandleMessage.ARM64.requirements
  probe : Equal Discv5.ChallengeFind.ARM64.requirements
  create : Equal Discv5.ChallengeNew.ARM64.requirements
  send : Equal Discv5.SendWhoareyou.ARM64.requirements

theorem callees : Callees :=
  ⟨ARM64.discv5_session_find.equal,
   ARM64.discv5_message_decrypt.equal,
   ARM64.discv5_handle_message.equal,
   ARM64.discv5_challenge_find.equal,
   ARM64.discv5_challenge_new.equal,
   ARM64.discv5_send_whoareyou.equal⟩

end Discv5.OnMessagePacket.ARM64
