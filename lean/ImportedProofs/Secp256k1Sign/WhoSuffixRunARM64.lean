import ImportedProofs.Secp256k1Sign.WhoSequenceRunARM64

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



open Discv5.SendMessage.ARM64 (PrefixEffect)
open Discv5.Random.ARM64

structure DrawPlan where
  wire : WirePlan
  sha : BitVec 64
  copy : BitVec 64
  calls : BranchWords

variable {D : DrawPlan}

structure SuffixPath (l : LinkLayout) (D : DrawPlan) (s : State) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (t : State)
    (y w : State) (step : List StoreBE.ARM64.Observation) (tr : List InstructionObservation) : Prop where
  counter : CounterStart l s i j.val pt keys sig t
  store : PrefixEffect (target l s.pc .storeCounter) t y step
  tail : TailEntry l s i j.val pt keys sig y
  draw : Taken l s i j.val .suffix 360 D.sha D.copy D.calls (invokeSite l .drawTail y) w tr

structure SuffixAccess (l : LinkLayout) (D : DrawPlan) (s : State) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (code : Address → Prop) (t : State) : Prop where
  entry : ∀ {y step}, PrefixEffect (target l s.pc .storeCounter) t y step → TailEntry l s i j.val pt keys sig y →
    SendMessage.Within (callerStackRegion (invokeSite l .drawTail y)) i.layout.stack ∧
      Entry (target l s.pc .drawTail) D.sha D.copy D.calls (invokeSite l .drawTail y)
  next : ∀ {y w step tr}, SuffixPath l D s i j pt keys sig t y w step tr →
    SequenceAccess l D.wire s i j pt keys sig code w

structure SuffixStates where
  stored : State
  drawn : State
  counter : List StoreBE.ARM64.Observation
  events : List InstructionObservation
  rest : SequenceStates

structure SuffixRun (l : LinkLayout) (D : DrawPlan) (s : State) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (code : Address → Prop) (t : State)
    (w : SuffixStates) : Prop where
  path : SuffixPath l D s i j pt keys sig t
    w.stored w.drawn w.counter w.events
  rest : SequenceRun l D.wire s i j pt keys sig code w.drawn w.rest

noncomputable def SuffixStates.observations (w : SuffixStates) (l : LinkLayout) (D : DrawPlan)
    (i : Input) (j : Fin 32) (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray) :=
  (w.counter,invokeEvents l .drawTail w.stored,w.events,
    w.rest.observations l D.wire i j pt keys sig w.drawn)

end Discv5.OnWhoareyou.ARM64
