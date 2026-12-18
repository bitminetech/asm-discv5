import ImportedProofs.Discv5OnMessagePacket.X86_64Clock
import ImportedProofs.Discv5OnMessagePacket.Effects
import Equal.Discv5SessionFindX86_64
import Equal.Discv5MessageDecryptX86_64
import Equal.Discv5HandleMessageX86_64
import Equal.Discv5ChallengeFindX86_64
import Equal.Discv5ChallengeNewX86_64
import Equal.Discv5SendWhoareyouX86_64

namespace Discv5.OnMessagePacket.X86_64
open Discv5.Baseline

set_option maxRecDepth 38000
set_option maxHeartbeats 3000000

/-- Probe and allocation invoke the same challenge lookup. -/
structure Links : Prop where
  session : Equal SessionFind.X86_64.requirements
  decrypt : Equal MessageDecrypt.X86_64.requirements
  dispatch : Equal HandleMessage.X86_64.requirements
  scan : Equal ChallengeFind.X86_64.requirements
  create : Equal ChallengeNew.X86_64.requirements
  send : Equal SendWhoareyou.X86_64.requirements
  calls : ∀ site : Site, callSiteMatches site = true

theorem links : Links :=
  ⟨X86_64.discv5_session_find.equal,
   X86_64.discv5_message_decrypt.equal,
   X86_64.discv5_handle_message.equal,
   X86_64.discv5_challenge_find.equal,
   X86_64.discv5_challenge_new.equal,
   X86_64.discv5_send_whoareyou.equal,
   every_call_site_exact⟩

end Discv5.OnMessagePacket.X86_64
