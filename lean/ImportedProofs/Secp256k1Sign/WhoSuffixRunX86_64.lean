import ImportedProofs.Secp256k1Sign.WhoSequenceRunX86_64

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



open Discv5.SendMessage.X86_64 (PrefixEffect)
open Discv5.Random.X86_64

structure DrawPlan where
  wire : WirePlan
  sha : Val
  disp : UInt32

variable {D : DrawPlan}

structure SuffixPath (l : LinkLayout) (D : DrawPlan) (s : Cpu) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (t : Cpu)
    (y w : Cpu) (step : List StoreBE.X86_64.Observation) (tr : List Crypto.X86_64.Event) : Prop where
  counter : CounterStart l s i j.val pt keys sig t
  store : PrefixEffect (target l s.rip .storeCounter) t y step
  tail : TailEntry l s i j.val pt keys sig y
  draw : Taken l s i j.val .suffix 376 D.sha D.disp D.wire.auth (invokeSite l .drawTail y) w tr

structure SuffixAccess (l : LinkLayout) (D : DrawPlan) (s : Cpu) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (code : Address → Prop) (t : Cpu) : Prop where
  entry : ∀ {y step}, PrefixEffect (target l s.rip .storeCounter) t y step → TailEntry l s i j.val pt keys sig y →
    SendMessage.Within (Reseed.X86_64.privateStack (invokeSite l .drawTail y)) i.layout.stack ∧
      Entry (target l s.rip .drawTail) D.sha D.disp (invokeSite l .drawTail y) D.wire.auth
  next : ∀ {y w step tr}, SuffixPath l D s i j pt keys sig t y w step tr →
    SequenceAccess l D.wire s i j pt keys sig code w

structure SuffixStates where
  stored : Cpu
  drawn : Cpu
  counter : List StoreBE.X86_64.Observation
  events : List Crypto.X86_64.Event
  rest : SequenceStates

structure SuffixRun (l : LinkLayout) (D : DrawPlan) (s : Cpu) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (code : Address → Prop) (t : Cpu)
    (w : SuffixStates) : Prop where
  path : SuffixPath l D s i j pt keys sig t
    w.stored w.drawn w.counter w.events
  rest : SequenceRun l D.wire s i j pt keys sig code w.drawn w.rest

noncomputable def SuffixStates.observations (w : SuffixStates) (l : LinkLayout)
    (i : Input) (j : Fin 32) (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray) :=
  (w.counter,invokeEvents l .drawTail w.stored,w.events,
    w.rest.observations l i j pt keys sig w.drawn)

end Discv5.OnWhoareyou.X86_64
