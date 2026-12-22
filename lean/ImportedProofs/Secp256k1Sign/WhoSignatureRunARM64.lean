import ImportedProofs.Secp256k1Sign.WhoReplyEndARM64
import ImportedProofs.Secp256k1Sign.WhoConditions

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

variable {R : ReplyPlan}

structure ReturnAccess (s : State) : Prop where
  restore : RecordBuild.ARM64.RestoreGrant s

structure SignatureAccess (l : LinkLayout) (R : ReplyPlan) (s : State) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys)
    (code : Address → Prop) (t : State) : Prop where
  ret : ReturnAccess s
  send : ∀ {sig}, IDSign.reference (signing i pt) = .ok sig →
    ReplyAccess l R s i j pt keys sig code t

abbrev SignatureResult := Option (ByteArray × ReplyStates)

structure SignatureRun (l : LinkLayout) (R : ReplyPlan) (s : State) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys)
    (code : Address → Prop) (t : State)
    (w : SignatureResult) : Prop where
  start : AfterSign s i j.val pt keys t
  outcome : match w with
    | none => Stopped l s i .badSignature t
    | some (sig,run) => ReplyRun l R s i j pt keys sig code t run

noncomputable def signatureEvents (l : LinkLayout) (R : ReplyPlan)
    (i : Input) (j : Fin 32) (pt : Vector UInt8 33) (keys : SessionKeys)
    (t : State) (w : SignatureResult) :=
  ((if w.isSome then none else some (decodedEvents (block l .exit) t)),
    w.map (fun v => v.2.observations l R i j pt keys v.1 t))

def SignatureReleases (l : LinkLayout) (i k : Input) (j : Fin 32)
    (keys keys' : SessionKeys) (code : Address → Prop) (x y : SignatureResult) :=
  match x, y with
  | none, none => True
  | some (_,a), some (_,b) => a.sequence.releases b.sequence l i k j keys keys' code
  | _, _ => False

end Discv5.OnWhoareyou.ARM64
