import ImportedProofs.Secp256k1Sign.WhoReplyEndX86_64
import ImportedProofs.Secp256k1Sign.WhoConditions

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.X86_64 (byteView)
open Discv5.Baseline (Address)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open Crypto.P256.PointLoad.X86_64 (parentTrace)

set_option maxHeartbeats 4200000
set_option maxRecDepth 46000
attribute [local irreducible] invokeSite PacketEncode.reference IDSign.reference publicKey

variable {l : LinkLayout} {s t u v : Cpu} {i k : Input} {j : Fin 32}
    {pt qt : Vector UInt8 33} {keys keys' : SessionKeys} {sig sig' : ByteArray}
    {code : Address → Prop} {actual : Nat} {bind : Fin 32 → SendMessage.X86_64.Binding}

open Discv5.PacketEncode.X86_64 (Peer)

variable {R : ReplyPlan}

structure ReturnAccess (s : Cpu) : Prop where
  live : s.ms = none
  back : canonical (IDVerify.X86_64.CallerABI.returnPC s) = true

structure SignatureAccess (l : LinkLayout) (R : ReplyPlan) (s : Cpu) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys)
    (code : Address → Prop) (t : Cpu) : Prop where
  ret : ReturnAccess s
  send : ∀ {sig}, IDSign.reference (signing i pt) = .ok sig →
    ReplyAccess l R s i j pt keys sig code t

abbrev SignatureResult := Option (ByteArray × ReplyStates)

structure SignatureRun (l : LinkLayout) (R : ReplyPlan) (s : Cpu) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys)
    (code : Address → Prop) (t : Cpu)
    (w : SignatureResult) : Prop where
  start : AfterSign s i j.val pt keys t
  outcome : match w with
    | none => Stopped l s i .badSignature t
    | some (sig,run) => ReplyRun l R s i j pt keys sig code t run

noncomputable def signatureEvents (l : LinkLayout)
    (i : Input) (j : Fin 32) (pt : Vector UInt8 33) (keys : SessionKeys)
    (t : Cpu) (w : SignatureResult) :=
  ((if w.isSome then none else some (parentTrace (block l .exit) t)),
    w.map (fun v => v.2.observations l i j pt keys v.1 t))

def SignatureReleases (l : LinkLayout) (i k : Input) (j : Fin 32)
    (keys keys' : SessionKeys) (code : Address → Prop) (x y : SignatureResult) :=
  match x, y with
  | none, none => True
  | some (_,a), some (_,b) => a.sequence.releases b.sequence l i k j keys keys' code
  | _, _ => False

end Discv5.OnWhoareyou.X86_64
