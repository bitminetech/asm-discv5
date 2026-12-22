import ImportedProofs.Secp256k1Sign.WhoDerivedPairRISCV64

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

structure HandshakePlan where
  auth : AuthPlan
  kdf : DeriveKeys.RISCV64.LinkLayout
  identities : PartySpace

variable {K : HandshakePlan}

structure KdfStates where
  opened : RegisterMachine
  remote : RegisterMachine
  issued : RegisterMachine
  first : RegisterMachine
  second : RegisterMachine
  localTrace : List Copy.RISCV64.Access
  remoteTrace : List Copy.RISCV64.Access
  log : DeriveKeys.RISCV64.Log
  out : RegisterMachine
  tested : RegisterMachine

structure KdfPath (r : Runtime layout ordinary) (K : HandshakePlan) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33)
    (s : CPU) (m : RegisterMachine)
    (w : KdfStates) : Prop where
  copies : AtDerive r K.auth.reply.draw.wire.place K.identities i j.val pt s m
    w.opened w.first w.remote w.second w.issued w.localTrace w.remoteTrace
  first : w.localTrace.length = 226
  second : w.remoteTrace.length = 226
  run : ∃ c : DeriveKeys.RISCV64.Invocation K.kdf, ∃ env : c.Environment, ∃ tick,
    KdfAccess r i w.issued c ∧ KdfRun r i j.val pt c env tick
      (deriveEntry r.link r.initial (both r K.auth.reply.draw.wire.place K.identities s w.first w.second))
      w.log w.out w.tested
  bound : w.log.steps ≤ DeriveKeys.RISCV64.limit
  live : Running r w.tested (derivedTest.step (projection layout w.out (deriveEntry r.link r.initial (both r K.auth.reply.draw.wire.place K.identities s w.first w.second))))
  result : AfterDerive r.initial i j.val pt (derivedTest.step (projection layout w.out (deriveEntry r.link r.initial (both r K.auth.reply.draw.wire.place K.identities s w.first w.second))))

structure HandshakeAccess (r : Runtime layout ordinary) (K : HandshakePlan) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33)
    (code : Addr → Prop) (s : CPU) (m : RegisterMachine) : Prop where
  copy : IdentityAccess r K.auth.reply.draw.wire.place K.identities i j.val s m
  free : ∀ b < 104, ¬held i (frameSP r.initial + BitVec.ofNat 64 b)
  kdf : ∀ {n z w v y xs ys}, AtDerive r K.auth.reply.draw.wire.place K.identities i j.val pt s m n z w v y xs ys →
    ∃ c : DeriveKeys.RISCV64.Invocation K.kdf, KdfAccess r i y c
  next : ∀ {w}, KdfPath r K i j pt s m w →
    DerivedAccess r K.auth i j pt code (derivedTest.step (projection layout w.out (deriveEntry r.link r.initial (both r K.auth.reply.draw.wire.place K.identities s w.first w.second)))) w.tested

structure HandshakeRun (r : Runtime layout ordinary) (K : HandshakePlan) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33)
    (code : Addr → Prop) (s : CPU) (m : RegisterMachine)
    (w : KdfStates) (out : DerivedResult) : Prop where
  kdf : KdfPath r K i j pt s m w
  rest : DerivedRun r K.auth i j pt code (derivedTest.step (projection layout w.out (deriveEntry r.link r.initial (both r K.auth.reply.draw.wire.place K.identities s w.first w.second)))) w.tested out

noncomputable def KdfStates.observations (w : KdfStates) (r : Runtime layout ordinary) (K : HandshakePlan)
    (i : Input) (j : Fin 32) (pt : Vector UInt8 33)
    (s : CPU) (out : DerivedResult) :=
  (identityEvents r K.auth.reply.draw.wire.place K.identities s w.first w.second,w.localTrace,w.remoteTrace,w.log,
    wrapperObservations (projection layout w.out (deriveEntry r.link r.initial (both r K.auth.reply.draw.wire.place K.identities s w.first w.second))) (block r.link (.test .derived)),
    derivedEvents r K.auth i j pt (derivedTest.step (projection layout w.out (deriveEntry r.link r.initial (both r K.auth.reply.draw.wire.place K.identities s w.first w.second)))) out)

end Discv5.OnWhoareyou.RISCV64
