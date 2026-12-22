import ImportedProofs.Secp256k1Sign.WhoSignedARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64
open Discv5.Copy.ARM64 (Observation)
open Discv5.SendMessage (Within)
open Discv5.DeriveKeys.ARM64 (Completed)
open Crypto.ARM64.Imported

set_option maxRecDepth 38000
set_option maxHeartbeats 3000000
attribute [local irreducible] publicKey ephemeral DeriveKeys.reference IDSign.reference invokeSite

variable {s t u v x y : State} {i k : Input} {j : Nat} {l : LinkLayout} {pt qt : Vector UInt8 33}
  {xs ys : List Observation}



open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

variable {layout : DeriveKeys.ARM64.LinkLayout} {scope peer : BorrowScope}
  {ev : List InstructionObservation}


open EthLibIdentity.Networking.Discv5 (SessionKeys)
variable {keys keys' : SessionKeys} {z w : State}

theorem DeriveCall.events (a : DeriveCall l s i j u) (b : DeriveCall l t k j v)
    (one : Derive.Returned layout scope i j u x ev)
    (two : Derive.Returned layout peer k j v y ev)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (left : AfterDerive s i j pt (derivedState l x))
    (right : AfterDerive t k j qt (derivedState l y))
    (pub : HandshakePublic i k) :
    decodedEvents (block l (.test .derived)) x = decodedEvents (block l (.test .derived)) y ∧
    (derivedState l x).pc = (derivedState l y).pc := by
  have good : (publicKey (ephemeral i)).isSome = true := by rw [left.key];rfl
  have next := left.pc
  rw [pc,pub.derived j left.wait good,← right.pc] at next
  refine ⟨?_,next⟩
  rw [derived_events,derived_events,one.result.pc,two.result.pc,a.back,b.back,pc]
  change [RecordBuild.ARM64.observation _ (derivedState l x).pc _ (derivedState l x).sp] =
    [RecordBuild.ARM64.observation _ (derivedState l y).pc _ (derivedState l y).sp]
  rw [next,left.active.stack,right.active.stack,one.result.stack,two.result.stack,a.stack,b.stack,sp]

theorem AtSign.events (a : AtSign l s i j pt keys x u) (b : AtSign l t k j qt keys' y v)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    invokeEvents l .sign x = invokeEvents l .sign y :=
  (plain_sign l).events pc sp a.ip b.ip a.before.active.stack b.before.active.stack

theorem SigningCall.events {rc rc'} (a : SigningCall l s i j pt u) (b : SigningCall l t k j qt v)
    (one : IDSign.ARM64.Returned u z rc)
    (two : IDSign.ARM64.Returned v w rc')
    (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (left : AfterSign s i j pt keys (signedState l z))
    (right : AfterSign t k j qt keys' (signedState l w))
    (pub : SigningPublic i k) :
    decodedEvents (block l (.test .signed)) z = decodedEvents (block l (.test .signed)) w ∧
    (signedState l z).pc = (signedState l w).pc := by
  have good : (DeriveKeys.reference (derivation i j)).isSome = true := by rw [left.derived];rfl
  have next := left.pc
  rw [pc,pub.signed j left.wait pt qt left.key right.key good,← right.pc] at next
  refine ⟨?_,next⟩
  rw [signed_events,signed_events,one.pc,two.pc,a.back,b.back,pc]
  change [RecordBuild.ARM64.observation _ (signedState l z).pc _ (signedState l z).sp] =
    [RecordBuild.ARM64.observation _ (signedState l w).pc _ (signedState l w).sp]
  rw [next,left.active.stack,right.active.stack,one.stack,two.stack,a.stack,b.stack,sp]

end Discv5.OnWhoareyou.ARM64
