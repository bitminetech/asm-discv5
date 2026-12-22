import ImportedProofs.Secp256k1Sign.WhoSignedX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read)
open Discv5.Copy.X86_64 (Observation Grants)
open Discv5.SendMessage (Within)
open Discv5.DeriveKeys.X86_64 (Completed)
open Crypto.HMACSHA256.X86_64 (savedBase)

set_option maxRecDepth 38000
set_option maxHeartbeats 3000000
attribute [local irreducible] publicKey ephemeral DeriveKeys.reference IDSign.reference invokeSite

variable {s t u v x y : Cpu} {i k : Input} {j : Nat} {l : LinkLayout} {pt qt : Vector UInt8 33}
  {xs ys : List Observation}
variable {g f : Grants}


open Crypto.Baseline (BorrowScope Authority)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Discv5.DeriveKeys.X86_64 (InstructionObservation)

variable {layout : DeriveKeys.X86_64.LinkLayout} {scope peer : BorrowScope}
  {auth other : Authority} {ev : List InstructionObservation}


open EthLibIdentity.Networking.Discv5 (SessionKeys)
variable {keys keys' : SessionKeys} {z w : Cpu}

theorem DeriveCall.events (a : DeriveCall l s i j u) (b : DeriveCall l t k j v)
    (one : Derive.Returned layout scope auth i j u x ev)
    (two : Derive.Returned layout peer other k j v y ev)
    (pc : s.rip = t.rip)
    (left : AfterDerive s i j pt (derivedState l x))
    (right : AfterDerive t k j qt (derivedState l y))
    (pub : HandshakePublic i k) :
    parentTrace (block l (.test .derived)) x = parentTrace (block l (.test .derived)) y ∧
    (derivedState l x).rip = (derivedState l y).rip := by
  have good : (publicKey (ephemeral i)).isSome = true := by rw [left.key];rfl
  have next := left.pc
  rw [pc,pub.derived j left.wait good,← right.pc] at next
  refine ⟨?_,next⟩
  rw [derived_events _ _ one.result.live,derived_events _ _ two.result.live,
    one.result.pc,two.result.pc,a.back,b.back,pc]

theorem AtSign.events (a : AtSign l s i j pt keys x u) (b : AtSign l t k j qt keys' y v)
    (pc : s.rip = t.rip) (sp : s.regs.rsp = t.regs.rsp) :
    invokeEvents l .sign x = invokeEvents l .sign y :=
  (plain_sign l).events pc sp a.ip b.ip a.before.active.stack b.before.active.stack a.before.active.live b.before.active.live

theorem SigningCall.events {p q} (a : SigningCall l s i j pt u) (b : SigningCall l t k j qt v)
    (one : IDSign.X86_64.Post p u z)
    (two : IDSign.X86_64.Post q v w)
    (pc : s.rip = t.rip)
    (left : AfterSign s i j pt keys (signedState l z))
    (right : AfterSign t k j qt keys' (signedState l w))
    (pub : SigningPublic i k) :
    parentTrace (block l (.test .signed)) z = parentTrace (block l (.test .signed)) w ∧
    (signedState l z).rip = (signedState l w).rip := by
  have good : (DeriveKeys.reference (derivation i j)).isSome = true := by rw [left.derived];rfl
  have next := left.pc
  rw [pc,pub.signed j left.wait pt qt left.key right.key good,← right.pc] at next
  refine ⟨?_,next⟩
  rw [signed_events _ _ one.live,signed_events _ _ two.live,one.pc,two.pc,a.back,b.back,pc]

end Discv5.OnWhoareyou.X86_64
