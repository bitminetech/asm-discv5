import ImportedProofs.Secp256k1Sign.WhoAuthCompleteARM64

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

variable {H : AuthPlan}

structure DerivedAccess (l : LinkLayout) (H : AuthPlan) (s : State) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33)
    (code : Address → Prop) (t : State) : Prop where
  ret : ReturnAccess s
  sign : ∀ {keys}, DeriveKeys.reference (derivation i j.val) = some keys →
    AuthAccess l H s i j pt keys code t

abbrev DerivedResult := Option (SessionKeys × AuthStates × SignatureResult)

structure DerivedRun (l : LinkLayout) (H : AuthPlan) (s : State) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33)
    (code : Address → Prop) (t : State)
    (w : DerivedResult) : Prop where
  start : AfterDerive s i j.val pt t
  outcome : match w with
    | none => Stopped l s i .badDerivation t
    | some (keys,signed,out) => AuthRun l H s i j pt keys code t signed out

noncomputable def derivedEvents (l : LinkLayout) (H : AuthPlan)
    (i : Input) (j : Fin 32) (pt : Vector UInt8 33)
    (t : State) (w : DerivedResult) :=
  ((if w.isSome then none else some (decodedEvents (block l .exit) t)),
    w.map (fun v => v.2.1.observations l H i j pt v.1 t v.2.2))

def DerivedReleases (l : LinkLayout) (i k : Input) (j : Fin 32)
    (code : Address → Prop) (x y : DerivedResult) :=
  match x, y with
  | none, none => True
  | some (keys,_,a), some (keys',_,b) =>
    SignatureReleases l i k j keys keys' code a b
  | _, _ => False

end Discv5.OnWhoareyou.ARM64
