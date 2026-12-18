import Equal.Discv5SessionFindX86_64
import Equal.Discv5MessageDecryptX86_64
import Equal.Discv5HandleMessageX86_64
import Equal.Discv5ChallengeFindX86_64
import Equal.Discv5ChallengeNewX86_64
import Equal.Discv5SendWhoareyouX86_64

namespace Discv5.OnMessagePacket.X86_64
open Discv5.Baseline

structure Callees : Prop where
  session : Equal Discv5.SessionFind.X86_64.requirements
  decrypt : Equal X86_64.discv5_message_decrypt.requirements
  dispatch : Equal Discv5.HandleMessage.X86_64.requirements
  probe : Equal Discv5.ChallengeFind.X86_64.requirements
  create : Equal Discv5.ChallengeNew.X86_64.requirements
  send : Equal Discv5.SendWhoareyou.X86_64.requirements

theorem callees : Callees :=
  ⟨X86_64.discv5_session_find.equal,
   X86_64.discv5_message_decrypt.equal,
   X86_64.discv5_handle_message.equal,
   X86_64.discv5_challenge_find.equal,
   X86_64.discv5_challenge_new.equal,
   X86_64.discv5_send_whoareyou.equal⟩

end Discv5.OnMessagePacket.X86_64
