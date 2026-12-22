import ImportedProofs.Secp256k1Sign.WhoSuffixPairARM64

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

variable {D : DrawPlan}

structure SenderPath (l : LinkLayout) (D : DrawPlan) (s : State) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (t : State)
    (y w : State) (tr : List InstructionObservation) (es : List Copy.ARM64.Observation) : Prop where
  draw : Taken l s i j.val .iv 312 D.sha D.copy D.calls t y tr
  data : ReadyIV i pt keys sig t.mem
  start : SenderStart D.sha D.copy D.calls l s i j.val pt keys sig t y tr
  sent : AtCounter l s i j.val pt keys sig y w es
  cost : es.length ≤ 164

structure SenderAccess (l : LinkLayout) (D : DrawPlan) (s : State) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (code : Address → Prop) (t : State) : Prop where
  entry : ∀ {y tr}, Taken l s i j.val .iv 312 D.sha D.copy D.calls t y tr →
    Copy.ARM64.Entry (invokeSite l .copyId y)
  store : ∀ {y w tr es}, SenderPath l D s i j pt keys sig t y w tr es →
    StoreBE.ARM64.Entry (target l s.pc .storeCounter) (invokeSite l .storeCounter w)
  next : ∀ {y w tr es}, SenderPath l D s i j pt keys sig t y w tr es →
    SuffixAccess l D s i j pt keys sig code (invokeSite l .storeCounter w)

structure SenderStates where
  drawn : State
  copied : State
  events : List InstructionObservation
  copy : List Copy.ARM64.Observation
  rest : SuffixStates

structure SenderRun (l : LinkLayout) (D : DrawPlan) (s : State) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (code : Address → Prop) (t : State)
    (w : SenderStates) : Prop where
  path : SenderPath l D s i j pt keys sig t
    w.drawn w.copied w.events w.copy
  rest : SuffixRun l D s i j pt keys sig code (invokeSite l .storeCounter w.copied) w.rest

noncomputable def SenderStates.observations (w : SenderStates) (l : LinkLayout) (D : DrawPlan)
    (i : Input) (j : Fin 32) (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray) :=
  (w.events,invokeEvents l .copyId w.drawn,w.copy,
    invokeEvents l .storeCounter w.copied,
    w.rest.observations l D i j pt keys sig)

end Discv5.OnWhoareyou.ARM64
