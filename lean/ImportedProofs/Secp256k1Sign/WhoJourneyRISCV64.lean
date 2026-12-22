import ImportedProofs.Secp256k1Sign.WhoAnswerPairRISCV64
import ImportedProofs.Secp256k1Sign.WhoIgnoredRISCV64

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

structure CallSchedule (K : HandshakePlan) where
  handshake : HandshakeSchedule K
  packet : ∀ scope : Crypto.Baseline.BorrowScope, Nat → Option (PeerWrite
    (translation K.auth.reply.draw.wire.place scope.protected scope.exclusive) K.auth.reply.draw.wire.place.ordinary)
  tick : Nat

structure Resources (r : Runtime layout ordinary) (K : HandshakePlan) (i : Input) (code : Addr → Prop) : Prop where
  input : Conditions i code
  opening : SearchEntry r K.auth.reply.draw.wire.place i
  active : ∀ j : Fin 32, waiting i = some j.val → AnswerAccess r K i j code

structure IdleStates where
  entry : RegisterMachine
  tested : RegisterMachine
  final : RegisterMachine
  found : RegisterMachine
  trace : List RequestFind.RISCV64.Access

inductive Journey where
  | idle (w : IdleStates)
  | answer (j : Fin 32) (w : KeyStates) (out : AnswerResult)

def Performed (r : Runtime layout ordinary) (K : HandshakePlan) (i : Input) (code : Addr → Prop) (z : Journey) : Prop :=
  match z with
  | .idle w => Ignored r K.auth.reply.draw.wire.place i w.entry w.found w.tested w.final w.trace ∧ w.trace.length ≤ 3941
  | .answer j w out => AnswerRun r K i j code w out

def Journey.early : Journey → Option IdleStates
  | .idle w => some w
  | .answer .. => none

def Journey.active : Journey → Option (Fin 32 × KeyStates × AnswerResult)
  | .idle _ => none
  | .answer j w out => some (j,w,out)

noncomputable def Journey.observations (z : Journey) (r : Runtime layout ordinary) (K : HandshakePlan) (i : Input) :=
  (path (route i),calls (route i),
    z.early.map (fun w => (w.trace,idleEvents r i w.found)),
    z.active.map (fun a => (a.1,a.2.1.observations r K i a.1 a.2.2)))

def Journey.releases (x y : Journey) (K : HandshakePlan) (i k : Input)
    (code : Addr → Prop) :=
  match x,y with
  | .idle _, .idle _ => True
  | .answer j _ a, .answer j' _ b => j = j' ∧ AnswerReleases K i k j code a b
  | _, _ => False

end Discv5.OnWhoareyou.RISCV64
