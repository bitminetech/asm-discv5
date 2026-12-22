import ImportedProofs.Secp256k1Sign.WhoAuthCompleteRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.RecordChange.RISCV64 (projection)
open Discv5.RecordBuild.RISCV64 (wrapperObservations)
open Discv5.PacketEncode.RISCV64 (ramView)
open EthLibIdentity.Networking.Discv5 (SessionKeys)

set_option maxRecDepth 54000
set_option maxHeartbeats 5300000
attribute [local irreducible] PacketEncode.reference IDSign.reference publicKey

variable {layout other : TranslatedMemory} {ordinary memory : Addr → Prop}
    {r : Runtime layout ordinary} {d : Runtime other memory} {p : Placement}
    {m n m' n' : RegisterMachine} {s t : CPU} {i k : Input} {j : Fin 32}
    {pt qt : Vector UInt8 33} {keys keys' : SessionKeys} {sig sig' : ByteArray}
    {code : Addr → Prop} {actual : Nat} {bind : Fin 32 → SendMessage.RISCV64.Binding}
    {a b c e : PartySpace}

open Discv5.PacketEncode.RISCV64 (translation)
open Discv5.Reseed.RISCV64 (PeerWrite)

variable {H : AuthPlan}

structure DerivedAccess (r : Runtime layout ordinary) (H : AuthPlan) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33)
    (code : Addr → Prop) (s : CPU) (m : RegisterMachine) : Prop where
  ret : ReturnAccess r
  sign : ∀ {keys}, DeriveKeys.reference (derivation i j.val) = some keys →
    AuthAccess r H i j pt keys code s m

abbrev DerivedResult := Option (SessionKeys × AuthStates × SignatureResult)

structure DerivedRun (r : Runtime layout ordinary) (H : AuthPlan) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33)
    (code : Addr → Prop) (s : CPU) (m : RegisterMachine)
    (w : DerivedResult) : Prop where
  start : AfterDerive r.initial i j.val pt s
  live : Running r m s
  outcome : match w with
    | none => ∃ n, Stopped r 60 i .badDerivation s m n
    | some (keys,signed,out) => AuthRun r H i j pt keys code s m signed out

noncomputable def derivedEvents (r : Runtime layout ordinary) (H : AuthPlan)
    (i : Input) (j : Fin 32) (pt : Vector UInt8 33)
    (s : CPU) (w : DerivedResult) :=
  ((if w.isSome then none else some (wrapperObservations s (block r.link .exit))),
    w.map (fun v => v.2.1.observations r H i j pt v.1 s v.2.2))

def DerivedReleases (H : AuthPlan) (i k : Input) (j : Fin 32)
    (code : Addr → Prop) (x y : DerivedResult) :=
  match x, y with
  | none, none => True
  | some (keys,_,a), some (keys',_,b) =>
    SignatureReleases H.reply i k j keys keys' code a b
  | _, _ => False

end Discv5.OnWhoareyou.RISCV64
