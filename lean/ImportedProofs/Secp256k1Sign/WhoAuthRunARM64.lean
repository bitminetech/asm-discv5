import ImportedProofs.Secp256k1Sign.WhoSignaturePairARM64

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

structure AuthPlan where
  reply : ReplyPlan
  program : IDSign.ARM64.LinkLayout
  /-- Extra caller bytes protected across the embedded signing schedule. -/
  caller : Address → Prop

variable {H : AuthPlan}

structure AuthStates where
  before : List InstructionObservation
  middle : List InstructionObservation
  after : List InstructionObservation
  entered : State
  signed : State
  out : State

structure AuthPath (l : LinkLayout) (H : AuthPlan) (s : State) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys)
    (t : State)
    (w : AuthStates) : Prop where
  before : AfterDerive s i j.val pt t
  derived : DeriveKeys.reference (derivation i j.val) = some keys
  site : AtSign l s i j.val pt keys t (invokeSite l .sign t)
  call : ∃ (scope : Crypto.Baseline.BorrowScope) (a : Crypto.Baseline.Authority)
      (env : BorrowEnvironment scope (fun _ => True)) (tick : Nat),
    (SignGrant H.program a scope s i (invokeSite l .sign t) ∧
      ∀ q, H.caller q → scope.protected q) ∧
    IDSign.ARM64.Embedded.Run H.program (invokeSite l .sign t) a env tick
      w.before w.middle w.after w.entered w.signed w.out ∧
    (∀ addr, scope.protected addr →
      ¬(IDSign.ARM64.callScope H.program (invokeSite l .sign t)).exclusive addr →
      w.out.mem.cells addr = (invokeSite l .sign t).mem.cells addr)
  returned : IDSign.ARM64.Returned (invokeSite l .sign t) w.out (w.signed.readReg64 .x0)
  result : AfterSign s i j.val pt keys (signedState l w.out)

structure AuthAccess (l : LinkLayout) (H : AuthPlan) (s : State) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys)
    (code : Address → Prop) (t : State) : Prop where
  host : ∃ (scope : Crypto.Baseline.BorrowScope) (a : Crypto.Baseline.Authority),
    (SignGrant H.program a scope s i (invokeSite l .sign t) ∧
      ∀ q, H.caller q → scope.protected q)
  next : ∀ {w}, AuthPath l H s i j pt keys t w →
    SignatureAccess l H.reply s i j pt keys code (signedState l w.out)

structure AuthRun (l : LinkLayout) (H : AuthPlan) (s : State) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys)
    (code : Address → Prop) (t : State)
    (w : AuthStates) (out : SignatureResult) : Prop where
  signed : AuthPath l H s i j pt keys t w
  rest : SignatureRun l H.reply s i j pt keys code (signedState l w.out) out

noncomputable def AuthStates.observations (w : AuthStates) (l : LinkLayout) (H : AuthPlan)
    (i : Input) (j : Fin 32) (pt : Vector UInt8 33) (keys : SessionKeys)
    (t : State) (out : SignatureResult) :=
  (invokeEvents l .sign t,(w.before,w.middle,w.after),
    decodedEvents (block l (.test .signed)) w.out,
    signatureEvents l H.reply i j pt keys (signedState l w.out) out)

end Discv5.OnWhoareyou.ARM64
