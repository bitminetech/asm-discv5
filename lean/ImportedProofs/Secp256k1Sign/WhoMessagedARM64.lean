import ImportedProofs.Secp256k1Sign.WhoWirePairARM64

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

variable {P : WirePlan}

open Discv5.RequestMessage.ARM64 (stack nested)

structure MessagePath (l : LinkLayout) (P : WirePlan) (s : State) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (code : Address → Prop) (t : State)
    (y : State) (tr : List RequestMessage.ARM64.Access) : Prop where
  start : MessageStart l s i j.val pt keys sig t
  result : AfterMessage l s i j.val pt keys sig t y tr

structure MessageAccess (l : LinkLayout) (P : WirePlan) (s : State) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (code : Address → Prop) (t : State) : Prop where
  first : SendMessage.Within ⟨(stack (invokeSite l .message t)).base,(stack (invokeSite l .message t)).size⟩ i.layout.stack
  second : SendMessage.Within ⟨(nested (invokeSite l .message t)).base,(nested (invokeSite l .message t)).size⟩ i.layout.stack
  entry : RequestMessage.ARM64.Entry (invokeSite l .message t)
  encode : ∀ {y tr}, MessagePath l P s i j pt keys sig code t y tr → EncodeAccess y
  wire : ∀ {y tr}, MessagePath l P s i j pt keys sig code t y tr →
    AtEncoder l s i j.val pt keys sig (invokeSite l .encode y) →
    WireAccess l P s i j pt keys sig code (invokeSite l .encode y)

structure MessageStates where
  returned : State
  events : List RequestMessage.ARM64.Access
  wire : WireStates

structure Messaged (l : LinkLayout) (P : WirePlan) (s : State) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (code : Address → Prop) (t : State)
    (w : MessageStates) : Prop where
  path : MessagePath l P s i j pt keys sig code t w.returned w.events
  cost : w.events.length ≤ 6800
  finish : Transmitted l P s i j pt keys sig code (invokeSite l .encode w.returned) w.wire

noncomputable def MessageStates.observations (w : MessageStates) (l : LinkLayout) (P : WirePlan)
    (i : Input) (j : Fin 32) (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (t : State) :=
  (invokeEvents l .message t,w.events,invokeEvents l .encode w.returned,
    w.wire.observations l P i j pt keys sig (invokeSite l .encode w.returned))

end Discv5.OnWhoareyou.ARM64
