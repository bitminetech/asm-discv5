import ImportedProofs.Secp256k1Sign.WhoSuffixPairX86_64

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

variable {D : DrawPlan}

structure SenderPath (l : LinkLayout) (D : DrawPlan) (s : Cpu) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (t : Cpu)
    (y w : Cpu) (tr : List Crypto.X86_64.Event) (es : List Copy.X86_64.Observation) : Prop where
  draw : Taken l s i j.val .iv 319 D.sha D.disp D.wire.auth t y tr
  data : ReadyIV i pt keys sig (byteView t.mem)
  start : SenderStart D.sha D.disp D.wire.auth D.wire.copy l s i j.val pt keys sig t y tr
  sent : AtCounter l s i j.val pt keys sig y w es
  cost : es.length = 36

structure SenderAccess (l : LinkLayout) (D : DrawPlan) (s : Cpu) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (code : Address → Prop) (t : Cpu) : Prop where
  sender : canonical (target l s.rip .copyId) = true
  counter : canonical (target l s.rip .storeCounter) = true
  tail : canonical (target l s.rip .drawTail) = true
  clear : PushClear s i
  entry : ∀ {y tr}, Taken l s i j.val .iv 319 D.sha D.disp D.wire.auth t y tr →
    Copy.X86_64.Entry D.wire.copy (invokeSite l .copyId y)
  store : ∀ {y w tr es}, SenderPath l D s i j pt keys sig t y w tr es →
    StoreBE.X86_64.Entry (target l s.rip .storeCounter) (invokeSite l .storeCounter w)
  next : ∀ {y w tr es}, SenderPath l D s i j pt keys sig t y w tr es →
    SuffixAccess l D s i j pt keys sig code (invokeSite l .storeCounter w)

structure SenderStates where
  drawn : Cpu
  copied : Cpu
  events : List Crypto.X86_64.Event
  copy : List Copy.X86_64.Observation
  rest : SuffixStates

structure SenderRun (l : LinkLayout) (D : DrawPlan) (s : Cpu) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (code : Address → Prop) (t : Cpu)
    (w : SenderStates) : Prop where
  path : SenderPath l D s i j pt keys sig t
    w.drawn w.copied w.events w.copy
  rest : SuffixRun l D s i j pt keys sig code (invokeSite l .storeCounter w.copied) w.rest

noncomputable def SenderStates.observations (w : SenderStates) (l : LinkLayout)
    (i : Input) (j : Fin 32) (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray) :=
  (w.events,invokeEvents l .copyId w.drawn,w.copy,
    invokeEvents l .storeCounter w.copied,
    w.rest.observations l i j pt keys sig)

end Discv5.OnWhoareyou.X86_64
