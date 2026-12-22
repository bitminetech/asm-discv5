import ImportedProofs.Secp256k1Sign.WhoSenderPairARM64
import ImportedProofs.Secp256k1Sign.WhoIVTraceARM64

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

structure InstalledPath (l : LinkLayout) (D : DrawPlan) (s : State) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (t : State)
    (y : State) (tr : List SessionPut.ARM64.Access) : Prop where
  start : PutStart l s i j.val pt keys sig t
  run : SessionPut.ExpectedARM64.Completed (target l s.pc .install) (s.pc + 276) t y tr
  result : AfterPut s i j.val keys t y
  cost : tr.length ≤ 123269

structure InstallAccess (l : LinkLayout) (D : DrawPlan) (s : State) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (code : Address → Prop) (t : State) : Prop where
  first : ∀ {y tr}, InstalledPath l D s i j pt keys sig t y tr →
    y.mem.canWrite ((chosenSlot i).base + 104) 8 = true
  second : ∀ {y tr}, InstalledPath l D s i j pt keys sig t y tr →
    (withCounter i y.mem).canWrite (i.layout.header.base + 32) 8 = true
  entry : ∀ {y tr}, InstalledPath l D s i j pt keys sig t y tr →
    SendMessage.Within (Random.ARM64.callerStackRegion (invokeSite l .drawIV y)) i.layout.stack ∧
      Random.ARM64.Entry (target l s.pc .drawIV) D.sha D.copy D.calls (invokeSite l .drawIV y)
  sender : ∀ {y tr}, InstalledPath l D s i j pt keys sig t y tr →
    SenderAccess l D s i j pt keys sig code (invokeSite l .drawIV y)

structure InstallStates where
  installed : State
  events : List SessionPut.ARM64.Access
  rest : SenderStates

structure InstallRun (l : LinkLayout) (D : DrawPlan) (s : State) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (code : Address → Prop) (t : State)
    (w : InstallStates) : Prop where
  path : InstalledPath l D s i j pt keys sig t w.installed w.events
  rest : SenderRun l D s i j pt keys sig code (invokeSite l .drawIV w.installed) w.rest

noncomputable def InstallStates.observations (w : InstallStates) (l : LinkLayout) (D : DrawPlan)
    (i : Input) (j : Fin 32) (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray) :=
  (w.events,invokeEvents l .drawIV w.installed,
    w.rest.observations l D i j pt keys sig)

end Discv5.OnWhoareyou.ARM64
