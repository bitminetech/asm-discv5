import ImportedProofs.Discv5OnMessagePacket.RISCV64Clock
import ImportedProofs.Discv5OnMessagePacket.Effects
import Equal.Discv5SessionFindRISCV64
import Equal.Discv5MessageDecryptRISCV64
import Equal.Discv5HandleMessageRISCV64
import Equal.Discv5ChallengeFindRISCV64
import Equal.Discv5ChallengeNewRISCV64
import Equal.Discv5SendWhoareyouRISCV64

namespace Discv5.OnMessagePacket.RISCV64
open Discv5.Baseline

set_option maxRecDepth 38000
set_option maxHeartbeats 3000000

/-- Probe and allocation invoke the same challenge lookup. -/
structure Links : Prop where
  session : Equal SessionFind.RISCV64.requirements
  decrypt : Equal MessageDecrypt.RISCV64.requirements
  dispatch : Equal HandleMessage.RISCV64.requirements
  scan : Equal ChallengeFind.RISCV64.requirements
  create : Equal ChallengeNew.RISCV64.requirements
  send : Equal SendWhoareyou.RISCV64.requirements
  calls : ∀ site ∈ sites, callSiteMatches site = true

theorem links : Links :=
  ⟨RISCV64.discv5_session_find.equal,
   RISCV64.discv5_message_decrypt.equal,
   RISCV64.discv5_handle_message.equal,
   RISCV64.discv5_challenge_find.equal,
   RISCV64.discv5_challenge_new.equal,
   RISCV64.discv5_send_whoareyou.equal,
   fun _ h => every_call_site_exact h⟩

end Discv5.OnMessagePacket.RISCV64
