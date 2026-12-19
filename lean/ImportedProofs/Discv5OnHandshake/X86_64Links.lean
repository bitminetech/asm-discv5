import ImportedProofs.Discv5OnHandshake.X86_64LocalSafety
import Equal.Discv5ChallengeFindX86_64
import Equal.Discv5ENRDecodeX86_64
import Equal.Discv5ByteEqualX86_64
import Equal.Discv5NodeFindX86_64
import Equal.Discv5IDVerifyX86_64
import Equal.Discv5CopyX86_64
import Equal.Discv5DeriveKeysX86_64
import Equal.Discv5MessageDecryptX86_64
import Equal.Discv5SessionPutX86_64
import Equal.Discv5NodeAddX86_64
import Equal.Discv5HandleMessageX86_64

namespace Discv5.OnHandshake.X86_64
open Discv5.Baseline

set_option maxRecDepth 38000
set_option maxHeartbeats 3000000

structure Links : Prop where
  scan : Equal ChallengeFind.X86_64.requirements
  decode : Equal ENRDecode.X86_64.requirements
  compare : Requirements.ByteEqual.X86_64.Expected
  find : Equal NodeFind.X86_64.requirements
  verify : Equal IDVerify.X86_64.requirements
  copy : Equal Copy.X86_64.requirements
  derive : Equal DeriveKeys.X86_64.requirements
  decrypt : Equal MessageDecrypt.X86_64.requirements
  put : Equal SessionPut.ExpectedX86_64.requirements
  add : Equal NodeAdd.X86_64.requirements
  dispatch : Equal HandleMessage.X86_64.requirements
  calls : ∀ site : Site, callSiteMatches site = true

theorem links : Links :=
  ⟨X86_64.discv5_challenge_find.equal,
   X86_64.discv5_enr_decode.equal,
   X86_64.discv5_equal.equal,
   X86_64.discv5_node_find.equal,
   X86_64.discv5_id_verify.equal,
   X86_64.discv5_copy.equal,
   X86_64.discv5_derive_keys.equal,
   X86_64.discv5_message_decrypt.equal,
   X86_64.discv5_session_put.equal,
   X86_64.discv5_node_add.equal,
   X86_64.discv5_handle_message.equal,
   every_call_site_exact⟩

end Discv5.OnHandshake.X86_64
