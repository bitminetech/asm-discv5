import ImportedProofs.Secp256k1Sign.WhoDerivedPairX86_64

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

structure HandshakePlan where
  auth : AuthPlan
  kdf : DeriveKeys.X86_64.LinkLayout

variable {K : HandshakePlan}

structure KdfStates where
  first : Cpu
  second : Cpu
  localTrace : List Copy.X86_64.Observation
  remoteTrace : List Copy.X86_64.Observation
  log : List DeriveKeys.X86_64.InstructionObservation
  out : Cpu

structure KdfPath (l : LinkLayout) (K : HandshakePlan) (s : Cpu) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33)
    (t : Cpu)
    (w : KdfStates) : Prop where
  copies : AtDerive K.auth.reply.draw.wire.copy l s i j.val pt t
    w.first w.second w.localTrace w.remoteTrace
  first : w.localTrace.length = 36
  second : w.remoteTrace.length = 36
  run : ∃ (scope : Crypto.Baseline.BorrowScope) (auth : Crypto.Baseline.Authority),
    KdfAccess K.kdf scope auth i (invokeSite l .derive w.second) ∧
    Derive.Returned K.kdf scope auth i j.val (invokeSite l .derive w.second) w.out w.log
  bound : w.log.length ≤ DeriveKeys.X86_64.limit
  result : AfterDerive s i j.val pt (derivedState l w.out)

structure HandshakeAccess (l : LinkLayout) (K : HandshakePlan) (s : Cpu) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33)
    (code : Address → Prop) (t : Cpu) : Prop where
  copy : IdentityAccess K.auth.reply.draw.wire.copy l s i j.val t
  exit : canonical (s.rip + 593) = true
  kdf : ∀ {u v xs ys}, AtDerive K.auth.reply.draw.wire.copy l s i j.val pt t u v xs ys →
    ∃ scope auth, KdfAccess K.kdf scope auth i (invokeSite l .derive v)
  next : ∀ {w}, KdfPath l K s i j pt t w →
    DerivedAccess l K.auth s i j pt code (derivedState l w.out)

structure HandshakeRun (l : LinkLayout) (K : HandshakePlan) (s : Cpu) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33)
    (code : Address → Prop) (t : Cpu)
    (w : KdfStates) (out : DerivedResult) : Prop where
  kdf : KdfPath l K s i j pt t w
  rest : DerivedRun l K.auth s i j pt code (derivedState l w.out) out

noncomputable def KdfStates.observations (w : KdfStates) (l : LinkLayout)
    (i : Input) (j : Fin 32) (pt : Vector UInt8 33)
    (t : Cpu) (out : DerivedResult) :=
  (identityEvents l t w.first w.second,w.localTrace,w.remoteTrace,w.log,
    parentTrace (block l (.test .derived)) w.out,
    derivedEvents l i j pt (derivedState l w.out) out)

end Discv5.OnWhoareyou.X86_64
