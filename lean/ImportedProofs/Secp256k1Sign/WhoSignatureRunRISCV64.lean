import ImportedProofs.Secp256k1Sign.WhoReplyEndRISCV64
import ImportedProofs.Secp256k1Sign.WhoConditions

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

variable {R : ReplyPlan}

structure ReturnAccess (r : Runtime layout ordinary) : Prop where
  restore : ExitAccess r
  even : r.initial.reg 1 &&& ~~~(1#64) = r.initial.reg 1

structure SignatureAccess (r : Runtime layout ordinary) (R : ReplyPlan) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys)
    (code : Addr → Prop) (s : CPU) (m : RegisterMachine) : Prop where
  ret : ReturnAccess r
  send : ∀ {sig}, IDSign.reference (signing i pt) = .ok sig →
    ReplyAccess r R i j pt keys sig code s m

abbrev SignatureResult := Option (ByteArray × ReplyStates)

structure SignatureRun (r : Runtime layout ordinary) (R : ReplyPlan) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys)
    (code : Addr → Prop) (s : CPU) (m : RegisterMachine)
    (w : SignatureResult) : Prop where
  start : AfterSign r.initial i j.val pt keys s
  live : Running r m s
  outcome : match w with
    | none => ∃ n, Stopped r 70 i .badSignature s m n
    | some (sig,run) => ReplyRun r R i j pt keys sig code s m run

noncomputable def signatureEvents (r : Runtime layout ordinary) (R : ReplyPlan)
    (i : Input) (j : Fin 32) (pt : Vector UInt8 33) (keys : SessionKeys)
    (s : CPU) (w : SignatureResult) :=
  ((if w.isSome then none else some (wrapperObservations s (block r.link .exit))),
    w.map (fun v => v.2.observations r R i j pt keys v.1 s))

def SignatureReleases (R : ReplyPlan) (i k : Input) (j : Fin 32)
    (keys keys' : SessionKeys) (code : Addr → Prop) (x y : SignatureResult) :=
  match x, y with
  | none, none => True
  | some (_,a), some (_,b) => a.sequence.releases b.sequence R.draw.wire i k j keys keys' code
  | _, _ => False

end Discv5.OnWhoareyou.RISCV64
