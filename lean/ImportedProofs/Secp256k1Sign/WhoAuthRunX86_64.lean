import ImportedProofs.Secp256k1Sign.WhoSignaturePairX86_64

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

structure AuthPlan where
  reply : ReplyPlan
  program : IDSign.X86_64.LinkLayout
  base : Val
  /-- Extra caller bytes protected across the embedded signing schedule. -/
  caller : Address → Prop

variable {H : AuthPlan}

structure AuthStates where
  events : List IDSign.X86_64.InstructionObservation
  out : Cpu

structure AuthPath (l : LinkLayout) (H : AuthPlan) (s : Cpu) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys)
    (t : Cpu)
    (w : AuthStates) : Prop where
  before : AfterDerive s i j.val pt t
  derived : DeriveKeys.reference (derivation i j.val) = some keys
  site : AtSign l s i j.val pt keys t (invokeSite l .sign t)
  call : ∃ c : IDSign.X86_64.Invocation H.program H.base, ∃ env : c.Environment, ∃ tick,
    c.cpu = (invokeSite l .sign t) ∧ (SignAccess c.outer s i c.cpu ∧ ∀ q, H.caller q → c.outer.protected q) ∧
    c.Scheduled env tick w.events w.out ∧ Crypto.X86_64.SHA.stablePlatform w.out = Crypto.X86_64.SHA.stablePlatform c.cpu ∧
    IDSign.X86_64.Post c.outer c.cpu w.out
  bound : w.events.length ≤ IDSign.X86_64.budget H.program (invokeSite l .sign t)
  result : AfterSign s i j.val pt keys (signedState l w.out)

structure AuthAccess (l : LinkLayout) (H : AuthPlan) (s : Cpu) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys)
    (code : Address → Prop) (t : Cpu) : Prop where
  ok : canonical (target l s.rip .sign) = true
  clear : PushClear s i
  host : ∃ c : IDSign.X86_64.Invocation H.program H.base,
    c.cpu = (invokeSite l .sign t) ∧ (SignAccess c.outer s i c.cpu ∧ ∀ q, H.caller q → c.outer.protected q)
  next : ∀ {w}, AuthPath l H s i j pt keys t w →
    SignatureAccess l H.reply s i j pt keys code (signedState l w.out)

structure AuthRun (l : LinkLayout) (H : AuthPlan) (s : Cpu) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys)
    (code : Address → Prop) (t : Cpu)
    (w : AuthStates) (out : SignatureResult) : Prop where
  signed : AuthPath l H s i j pt keys t w
  rest : SignatureRun l H.reply s i j pt keys code (signedState l w.out) out

noncomputable def AuthStates.observations (w : AuthStates) (l : LinkLayout)
    (i : Input) (j : Fin 32) (pt : Vector UInt8 33) (keys : SessionKeys)
    (t : Cpu) (out : SignatureResult) :=
  (invokeEvents l .sign t,w.events,
    parentTrace (block l (.test .signed)) w.out,
    signatureEvents l i j pt keys (signedState l w.out) out)

end Discv5.OnWhoareyou.X86_64
