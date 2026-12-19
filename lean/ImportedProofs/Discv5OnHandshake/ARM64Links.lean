import ImportedProofs.Discv5OnHandshake.ARM64LocalSafety
import Equal.Discv5ChallengeFindARM64
import Equal.Discv5ENRDecodeARM64
import Equal.Discv5ByteEqualARM64
import Equal.Discv5NodeFindARM64
import Equal.Discv5IDVerifyARM64
import Equal.Discv5CopyARM64
import Equal.Discv5DeriveKeysARM64
import Equal.Discv5MessageDecryptARM64
import Equal.Discv5SessionPutARM64
import Equal.Discv5NodeAddARM64
import Equal.Discv5HandleMessageARM64

namespace Discv5.OnHandshake.ARM64
open Discv5.Baseline

set_option maxRecDepth 38000
set_option maxHeartbeats 3000000

structure Links : Prop where
  scan : Equal ChallengeFind.ARM64.requirements
  decode : Equal ENRDecode.ARM64.requirements
  compare : Requirements.ByteEqual.ARM64.Expected
  find : Equal NodeFind.ARM64.requirements
  verify : Equal IDVerify.ARM64.requirements
  copy : Equal Copy.ARM64.requirements
  derive : Equal DeriveKeys.ARM64.requirements
  decrypt : Equal MessageDecrypt.ARM64.requirements
  put : Equal SessionPut.ExpectedARM64.requirements
  add : Equal NodeAdd.ARM64.requirements
  dispatch : Equal HandleMessage.ARM64.requirements
  calls : ∀ site : Site, linkedCall site = true

theorem links : Links :=
  ⟨ARM64.discv5_challenge_find.equal,
   ARM64.discv5_enr_decode.equal,
   ARM64.discv5_equal.equal,
   ARM64.discv5_node_find.equal,
   ARM64.discv5_id_verify.equal,
   ARM64.discv5_copy.equal,
   ARM64.discv5_derive_keys.equal,
   ARM64.discv5_message_decrypt.equal,
   ARM64.discv5_session_put.equal,
   ARM64.discv5_node_add.equal,
   ARM64.discv5_handle_message.equal,
   every_call_linked⟩

end Discv5.OnHandshake.ARM64
