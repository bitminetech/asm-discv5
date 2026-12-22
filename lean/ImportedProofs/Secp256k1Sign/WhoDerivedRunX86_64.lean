import ImportedProofs.Secp256k1Sign.WhoAuthCompleteX86_64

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

variable {H : AuthPlan}

structure DerivedAccess (l : LinkLayout) (H : AuthPlan) (s : Cpu) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33)
    (code : Address → Prop) (t : Cpu) : Prop where
  ret : ReturnAccess s
  sign : ∀ {keys}, DeriveKeys.reference (derivation i j.val) = some keys →
    AuthAccess l H s i j pt keys code t

abbrev DerivedResult := Option (SessionKeys × AuthStates × SignatureResult)

structure DerivedRun (l : LinkLayout) (H : AuthPlan) (s : Cpu) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33)
    (code : Address → Prop) (t : Cpu)
    (w : DerivedResult) : Prop where
  start : AfterDerive s i j.val pt t
  outcome : match w with
    | none => Stopped l s i .badDerivation t
    | some (keys,signed,out) => AuthRun l H s i j pt keys code t signed out

noncomputable def derivedEvents (l : LinkLayout)
    (i : Input) (j : Fin 32) (pt : Vector UInt8 33)
    (t : Cpu) (w : DerivedResult) :=
  ((if w.isSome then none else some (parentTrace (block l .exit) t)),
    w.map (fun v => v.2.1.observations l i j pt v.1 t v.2.2))

def DerivedReleases (l : LinkLayout) (i k : Input) (j : Fin 32)
    (code : Address → Prop) (x y : DerivedResult) :=
  match x, y with
  | none, none => True
  | some (keys,_,a), some (keys',_,b) =>
    SignatureReleases l i k j keys keys' code a b
  | _, _ => False

end Discv5.OnWhoareyou.X86_64
