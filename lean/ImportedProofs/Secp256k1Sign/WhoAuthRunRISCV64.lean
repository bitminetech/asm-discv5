import ImportedProofs.Secp256k1Sign.WhoSignaturePairRISCV64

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

structure AuthPlan where
  reply : ReplyPlan
  program : IDSign.RISCV64.LinkLayout

variable {H : AuthPlan}

structure AuthStates where
  events : List Access
  cost : Nat
  tested : RegisterMachine
  out : RegisterMachine

structure AuthPath (r : Runtime layout ordinary) (H : AuthPlan) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys)
    (s : CPU) (m : RegisterMachine)
    (w : AuthStates) : Prop where
  before : AfterDerive r.initial i j.val pt s
  derived : DeriveKeys.reference (derivation i j.val) = some keys
  live : Running r m s
  call : ∃ c : IDSign.RISCV64.Invocation H.program, ∃ env : c.Environment, ∃ tick,
    Invoked r 60 .sign .sign s m c.entered ∧
    SignRun r i j.val pt keys c env tick s (invoke r .sign .sign s) w.events w.cost w.out w.tested
  bound : w.cost ≤ IDSign.RISCV64.invocationBound H.program
  tested : Running r w.tested (signedTest.step (projection layout w.out (invoke r .sign .sign s)))
  result : AfterSign r.initial i j.val pt keys (signedTest.step (projection layout w.out (invoke r .sign .sign s)))

structure AuthAccess (r : Runtime layout ordinary) (H : AuthPlan) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys)
    (code : Addr → Prop) (s : CPU) (m : RegisterMachine) : Prop where
  host : ∀ z, Invoked r 60 .sign .sign s m z →
    ∃ c : IDSign.RISCV64.Invocation H.program, c.entered = z ∧
      Window r i c.layout c.ordinary ∧ SignAccess c r.initial i
  next : ∀ {w}, AuthPath r H i j pt keys s m w →
    SignatureAccess r H.reply i j pt keys code (signedTest.step (projection layout w.out (invoke r .sign .sign s))) w.tested

structure AuthRun (r : Runtime layout ordinary) (H : AuthPlan) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys)
    (code : Addr → Prop) (s : CPU) (m : RegisterMachine)
    (w : AuthStates) (out : SignatureResult) : Prop where
  signed : AuthPath r H i j pt keys s m w
  rest : SignatureRun r H.reply i j pt keys code (signedTest.step (projection layout w.out (invoke r .sign .sign s))) w.tested out

noncomputable def AuthStates.observations (w : AuthStates) (r : Runtime layout ordinary) (H : AuthPlan)
    (i : Input) (j : Fin 32) (pt : Vector UInt8 33) (keys : SessionKeys)
    (s : CPU) (out : SignatureResult) :=
  (invokeEvents r .sign s,(w.events,w.cost),
    wrapperObservations (projection layout w.out (invoke r .sign .sign s)) (block r.link (.test .signed)),
    signatureEvents r H.reply i j pt keys (signedTest.step (projection layout w.out (invoke r .sign .sign s))) out)

end Discv5.OnWhoareyou.RISCV64
