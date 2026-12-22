import ImportedProofs.Secp256k1Sign.WhoWirePairX86_64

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

variable {P : WirePlan}

open Discv5.RequestMessage.X86_64 (stack nested)

structure MessagePath (l : LinkLayout) (P : WirePlan) (s : Cpu) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (code : Address → Prop) (t : Cpu)
    (y : Cpu) (tr : List RequestMessage.X86_64.Access) : Prop where
  start : MessageStart P.finish l s i j.val pt keys sig t
  result : AfterMessage l s i j.val pt keys sig t y tr

structure MessageAccess (l : LinkLayout) (P : WirePlan) (s : Cpu) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (code : Address → Prop) (t : Cpu) : Prop where
  messagePC : canonical (target l s.rip .message) = true
  encodePC : canonical (target l s.rip .encode) = true
  clear : PushClear s i
  first : SendMessage.Within ⟨(stack (invokeSite l .message t)).base,(stack (invokeSite l .message t)).size⟩ i.layout.stack
  second : SendMessage.Within ⟨(nested (invokeSite l .message t)).base,(nested (invokeSite l .message t)).size⟩ i.layout.stack
  entry : RequestMessage.X86_64.Entry P.finish (invokeSite l .message t)
  wire : ∀ {y tr}, MessagePath l P s i j pt keys sig code t y tr →
    AtEncoder l s i j.val pt keys sig (invokeSite l .encode y) →
    WireAccess l P s i j pt keys sig code (invokeSite l .encode y)

structure MessageStates where
  returned : Cpu
  events : List RequestMessage.X86_64.Access
  wire : WireStates

structure Messaged (l : LinkLayout) (P : WirePlan) (s : Cpu) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (code : Address → Prop) (t : Cpu)
    (w : MessageStates) : Prop where
  path : MessagePath l P s i j pt keys sig code t w.returned w.events
  cost : w.events.length ≤ 1750
  finish : Transmitted l P s i j pt keys sig code (invokeSite l .encode w.returned) w.wire

noncomputable def MessageStates.observations (w : MessageStates) (l : LinkLayout)
    (i : Input) (j : Fin 32) (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (t : Cpu) :=
  (invokeEvents l .message t,w.events,invokeEvents l .encode w.returned,
    w.wire.observations l i j pt keys sig (invokeSite l .encode w.returned))

end Discv5.OnWhoareyou.X86_64
