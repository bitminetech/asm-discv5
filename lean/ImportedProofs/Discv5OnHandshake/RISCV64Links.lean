import ImportedProofs.Discv5OnHandshake.RISCV64LocalSafety
import Equal.Discv5ChallengeFindRISCV64
import Equal.Discv5ENRDecodeRISCV64
import Equal.Discv5ByteEqualRISCV64
import Equal.Discv5NodeFindRISCV64
import Equal.Discv5IDVerifyRISCV64
import Equal.Discv5CopyRISCV64
import Equal.Discv5DeriveKeysRISCV64
import Equal.Discv5MessageDecryptRISCV64
import Equal.Discv5SessionPutRISCV64
import Equal.Discv5NodeAddRISCV64
import Equal.Discv5HandleMessageRISCV64

namespace Discv5.OnHandshake.RISCV64
open Discv5.Baseline

set_option maxRecDepth 38000
set_option maxHeartbeats 3000000

structure Links : Prop where
  scan : Equal ChallengeFind.RISCV64.requirements
  decode : Equal ENRDecode.RISCV64.requirements
  compare : Requirements.ByteEqual.RISCV64.Expected
  find : Equal NodeFind.RISCV64.requirements
  verify : Equal IDVerify.RISCV64.requirements
  copy : Equal Copy.RISCV64.requirements
  derive : Equal DeriveKeys.RISCV64.requirements
  decrypt : Equal MessageDecrypt.RISCV64.requirements
  put : Equal SessionPut.RISCV64.requirements
  add : Equal NodeAdd.RISCV64.requirements
  dispatch : Equal HandleMessage.RISCV64.requirements
  calls : ∀ site ∈ sites, callSiteMatches site = true

theorem links : Links :=
  ⟨RISCV64.discv5_challenge_find.equal,
   RISCV64.discv5_enr_decode.equal,
   RISCV64.discv5_equal.equal,
   RISCV64.discv5_node_find.equal,
   RISCV64.discv5_id_verify.equal,
   RISCV64.discv5_copy.equal,
   RISCV64.discv5_derive_keys.equal,
   RISCV64.discv5_message_decrypt.equal,
   RISCV64.discv5_session_put.equal,
   RISCV64.discv5_node_add.equal,
   RISCV64.discv5_handle_message.equal,
   fun _ h => every_call_site_exact h⟩

end Discv5.OnHandshake.RISCV64
