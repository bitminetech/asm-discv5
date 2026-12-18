import Equal.Discv5SessionFindRISCV64
import Equal.Discv5MessageDecryptRISCV64
import Equal.Discv5HandleMessageRISCV64
import Equal.Discv5ChallengeFindRISCV64
import Equal.Discv5ChallengeNewRISCV64
import Equal.Discv5SendWhoareyouRISCV64

namespace Discv5.OnMessagePacket.RISCV64
open Discv5.Baseline

structure Callees : Prop where
  session : Equal Discv5.SessionFind.RISCV64.requirements
  decrypt : Equal RISCV64.discv5_message_decrypt.requirements
  dispatch : Equal Discv5.HandleMessage.RISCV64.requirements
  probe : Equal Discv5.ChallengeFind.RISCV64.requirements
  create : Equal Discv5.ChallengeNew.RISCV64.requirements
  send : Equal Discv5.SendWhoareyou.RISCV64.requirements

theorem callees : Callees :=
  ⟨RISCV64.discv5_session_find.equal,
   RISCV64.discv5_message_decrypt.equal,
   RISCV64.discv5_handle_message.equal,
   RISCV64.discv5_challenge_find.equal,
   RISCV64.discv5_challenge_new.equal,
   RISCV64.discv5_send_whoareyou.equal⟩

end Discv5.OnMessagePacket.RISCV64
