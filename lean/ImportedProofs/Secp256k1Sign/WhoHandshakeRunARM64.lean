import ImportedProofs.Secp256k1Sign.WhoDerivedPairARM64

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

structure HandshakePlan where
  auth : AuthPlan
  kdf : DeriveKeys.ARM64.LinkLayout

variable {K : HandshakePlan}

structure KdfStates where
  first : State
  second : State
  localTrace : List Copy.ARM64.Observation
  remoteTrace : List Copy.ARM64.Observation
  log : List InstructionObservation
  out : State

structure KdfPath (l : LinkLayout) (K : HandshakePlan) (s : State) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33)
    (t : State)
    (w : KdfStates) : Prop where
  copies : AtDerive l s i j.val pt t
    w.first w.second w.localTrace w.remoteTrace
  first : w.localTrace.length ≤ 164
  second : w.remoteTrace.length ≤ 164
  run : ∃ (scope : Crypto.Baseline.BorrowScope),
    KdfAccess K.kdf scope i (invokeSite l .derive w.second) ∧
    Derive.Returned K.kdf scope i j.val (invokeSite l .derive w.second) w.out w.log
  bound : w.log.length ≤ DeriveKeys.ARM64.limit
  result : AfterDerive s i j.val pt (derivedState l w.out)

structure HandshakeAccess (l : LinkLayout) (K : HandshakePlan) (s : State) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33)
    (code : Address → Prop) (t : State) : Prop where
  copy : IdentityAccess l s i j.val t
  kdf : ∀ {u v xs ys}, AtDerive l s i j.val pt t u v xs ys →
    ∃ scope, KdfAccess K.kdf scope i (invokeSite l .derive v)
  next : ∀ {w}, KdfPath l K s i j pt t w →
    DerivedAccess l K.auth s i j pt code (derivedState l w.out)

structure HandshakeRun (l : LinkLayout) (K : HandshakePlan) (s : State) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33)
    (code : Address → Prop) (t : State)
    (w : KdfStates) (out : DerivedResult) : Prop where
  kdf : KdfPath l K s i j pt t w
  rest : DerivedRun l K.auth s i j pt code (derivedState l w.out) out

noncomputable def KdfStates.observations (w : KdfStates) (l : LinkLayout) (K : HandshakePlan)
    (i : Input) (j : Fin 32) (pt : Vector UInt8 33)
    (t : State) (out : DerivedResult) :=
  (identityEvents l t w.first w.second,w.localTrace,w.remoteTrace,w.log,
    decodedEvents (block l (.test .derived)) w.out,
    derivedEvents l K.auth i j pt (derivedState l w.out) out)

end Discv5.OnWhoareyou.ARM64
