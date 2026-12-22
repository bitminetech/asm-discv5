import ImportedProofs.Secp256k1Sign.WhoReplyPairARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

set_option maxHeartbeats 4200000
set_option maxRecDepth 46000
attribute [local irreducible] invokeSite PacketEncode.reference IDSign.reference publicKey

variable {l : LinkLayout} {s t u v : State} {i k : Input} {j : Fin 32}
    {pt qt : Vector UInt8 33} {keys keys' : SessionKeys} {sig sig' : ByteArray}
    {code : Address → Prop} {actual : Nat} {bind : Fin 32 → SendMessage.ARM64.Binding}

open Discv5.PacketEncode.ARM64 (Peer)

variable {R : ReplyPlan} {w : ReplyStates}

theorem ReplyRun.finished (h : ReplyRun l R s i j pt keys sig code t w) :
    Sent l s i (scanLoan i.layout code) w.sequence.message.wire.delivery.scanned :=
  h.rest.rest.rest.rest.message.finish.delivered.result

end Discv5.OnWhoareyou.ARM64
