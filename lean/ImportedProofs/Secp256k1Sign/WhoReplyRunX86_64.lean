import ImportedProofs.Secp256k1Sign.WhoInstallPairX86_64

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

structure ReplyPlan where
  draw : DrawPlan
  owner : SessionFind.X86_64.Authority
  findCopy : Copy.X86_64.Grants
  putCopy : Copy.X86_64.Grants

variable {R : ReplyPlan}

structure ReplyAccess (l : LinkLayout) (R : ReplyPlan) (s : Cpu) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (code : Address → Prop) (t : Cpu) : Prop where
  pointPC : canonical (target l s.rip .copyPoint) = true
  putPC : canonical (target l s.rip .install) = true
  clear : PushClear s i
  point : Copy.X86_64.Entry R.draw.wire.copy (invokeSite l .copyPoint t)
  stack : ∀ {y tr}, AtPut R.draw.wire.copy l s i j.val pt keys sig t y tr →
    SendMessage.Within ⟨(SessionPut.ExpectedX86_64.privateStack (invokeSite l .install y)).base,
      (SessionPut.ExpectedX86_64.privateStack (invokeSite l .install y)).size⟩ i.layout.stack
  put : ∀ {y tr}, AtPut R.draw.wire.copy l s i j.val pt keys sig t y tr →
    SessionPut.ExpectedX86_64.EntryPolicy R.owner R.findCopy R.putCopy (s.rip + 282) (invokeSite l .install y)
  next : ∀ {y tr}, AtPut R.draw.wire.copy l s i j.val pt keys sig t y tr →
    InstallAccess l R.draw R.owner R.findCopy R.putCopy s i j pt keys sig code (invokeSite l .install y)

structure ReplyStates where
  copied : Cpu
  events : List Copy.X86_64.Observation
  rest : InstallStates

structure ReplyRun (l : LinkLayout) (R : ReplyPlan) (s : Cpu) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (code : Address → Prop) (t : Cpu)
    (w : ReplyStates) : Prop where
  input : DeliveryInput i j pt keys sig code
  copied : AtPut R.draw.wire.copy l s i j.val pt keys sig t w.copied w.events
  cost : w.events.length = 37
  rest : InstallRun l R.draw R.owner R.findCopy R.putCopy s i j pt keys sig code (invokeSite l .install w.copied) w.rest

def ReplyStates.sequence (w : ReplyStates) := w.rest.rest.rest.rest

noncomputable def ReplyStates.observations (w : ReplyStates) (l : LinkLayout)
    (i : Input) (j : Fin 32) (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (t : Cpu) :=
  (invokeEvents l .copyPoint t,w.events,invokeEvents l .install w.copied,
    w.rest.observations l i j pt keys sig)

end Discv5.OnWhoareyou.X86_64
