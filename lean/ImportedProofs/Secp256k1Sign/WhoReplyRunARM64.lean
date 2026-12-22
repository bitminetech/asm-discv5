import ImportedProofs.Secp256k1Sign.WhoInstallPairARM64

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

structure ReplyPlan where
  draw : DrawPlan

variable {R : ReplyPlan}

structure ReplyAccess (l : LinkLayout) (R : ReplyPlan) (s : State) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (code : Address → Prop) (t : State) : Prop where
  point : Copy.ARM64.Entry (invokeSite l .copyPoint t)
  first : ∀ {y tr}, AtPut l s i j.val pt keys sig t y tr →
    SendMessage.Within (⟨(invokeSite l .install y).sp - 96,96⟩ : Crypto.Baseline.Region) i.layout.stack
  second : ∀ {y tr}, AtPut l s i j.val pt keys sig t y tr →
    SendMessage.Within (⟨(invokeSite l .install y).sp - 96 - 96,96⟩ : Crypto.Baseline.Region) i.layout.stack
  put : ∀ {y tr}, AtPut l s i j.val pt keys sig t y tr →
    SessionPut.ExpectedARM64.EntryPolicy (target l s.pc .install) (s.pc + 276) (invokeSite l .install y)
  next : ∀ {y tr}, AtPut l s i j.val pt keys sig t y tr →
    InstallAccess l R.draw s i j pt keys sig code (invokeSite l .install y)

structure ReplyStates where
  copied : State
  events : List Copy.ARM64.Observation
  rest : InstallStates

structure ReplyRun (l : LinkLayout) (R : ReplyPlan) (s : State) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (code : Address → Prop) (t : State)
    (w : ReplyStates) : Prop where
  input : DeliveryInput i j pt keys sig code
  copied : AtPut l s i j.val pt keys sig t w.copied w.events
  cost : w.events.length ≤ 169
  rest : InstallRun l R.draw s i j pt keys sig code (invokeSite l .install w.copied) w.rest

def ReplyStates.sequence (w : ReplyStates) := w.rest.rest.rest.rest

noncomputable def ReplyStates.observations (w : ReplyStates) (l : LinkLayout) (R : ReplyPlan)
    (i : Input) (j : Fin 32) (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (t : State) :=
  (invokeEvents l .copyPoint t,w.events,invokeEvents l .install w.copied,
    w.rest.observations l R.draw i j pt keys sig)

end Discv5.OnWhoareyou.ARM64
