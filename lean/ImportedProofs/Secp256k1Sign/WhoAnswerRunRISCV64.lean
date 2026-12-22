import ImportedProofs.Secp256k1Sign.WhoHandshakePairRISCV64
import ImportedProofs.Secp256k1Sign.WhoBadPairRISCV64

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

structure KeyStates where
  trace : KeyTrace
  out : CPU × RegisterMachine
  last : RegisterMachine

structure AnswerAccess (r : Runtime layout ordinary) (K : HandshakePlan) (i : Input) (j : Fin 32) (code : Addr → Prop) : Prop where
  entry : AnswerEntry r K.auth.reply.draw.wire.place K.auth.reply.draw.keyArea K.auth.reply.draw.image i j.val
  next : ∀ {pt} {w : KeyStates}, KeyRun r K.auth.reply.draw.wire.place K.auth.reply.draw.keyArea K.auth.reply.draw.image i j.val w.trace w.out w.last →
    Accepted r i j.val pt w.last (testedKey r.initial w.out.1) →
    HandshakeAccess r K i j pt code (testedKey r.initial w.out.1) w.last

abbrev AnswerResult := Option (Vector UInt8 33 × KdfStates × DerivedResult)

structure AnswerRun (r : Runtime layout ordinary) (K : HandshakePlan) (i : Input) (j : Fin 32) (code : Addr → Prop)
    (w : KeyStates) (out : AnswerResult) : Prop where
  start : AnswerEntry r K.auth.reply.draw.wire.place K.auth.reply.draw.keyArea K.auth.reply.draw.image i j.val
  checked : KeyRun r K.auth.reply.draw.wire.place K.auth.reply.draw.keyArea K.auth.reply.draw.image i j.val w.trace w.out w.last
  outcome : match out with
    | none => ∃ final, Invalid r i w.out w.last final
    | some (pt,key,result) => HandshakeRun r K i j pt code (testedKey r.initial w.out.1) w.last key result

noncomputable def KeyStates.observations (w : KeyStates) (r : Runtime layout ordinary) (K : HandshakePlan)
    (i : Input) (j : Fin 32) (out : AnswerResult) :=
  (w.trace,(if out.isSome then w.trace.localEvents else badEvents r w.trace w.out.1),
    out.map (fun z => z.2.1.observations r K i j z.1 (testedKey r.initial w.out.1) z.2.2))

def AnswerReleases (K : HandshakePlan) (i k : Input) (j : Fin 32)
    (code : Addr → Prop) (x y : AnswerResult) :=
  match x, y with
  | none, none => True
  | some (_,_,a), some (_,_,b) => DerivedReleases K.auth i k j code a b
  | _, _ => False

end Discv5.OnWhoareyou.RISCV64
