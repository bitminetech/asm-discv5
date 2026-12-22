import ImportedProofs.Secp256k1Sign.WhoSenderPairX86_64
import ImportedProofs.Secp256k1Sign.WhoIVTraceX86_64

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

variable {owner owner' : SessionFind.X86_64.Authority} {g f g' f' : Copy.X86_64.Grants}

structure InstalledPath (l : LinkLayout) (D : DrawPlan) (owner : SessionFind.X86_64.Authority) (g f : Copy.X86_64.Grants) (s : Cpu) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (t : Cpu)
    (y : Cpu) (tr : List SessionPut.X86_64.Access) : Prop where
  start : PutStart owner g f l s i j.val pt keys sig t
  run : SessionPut.ExpectedX86_64.Completed (s.rip + 282) t y tr
  result : AfterPut s i j.val keys t y
  cost : tr.length ≤ 157585

structure InstallAccess (l : LinkLayout) (D : DrawPlan) (owner : SessionFind.X86_64.Authority) (g f : Copy.X86_64.Grants) (s : Cpu) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (code : Address → Prop) (t : Cpu) : Prop where
  ok : canonical (target l s.rip .drawIV) = true
  clear : PushClear s i
  entry : ∀ {y tr}, InstalledPath l D owner g f s i j pt keys sig t y tr →
    SendMessage.Within (Reseed.X86_64.privateStack (invokeSite l .drawIV y)) i.layout.stack ∧
      Random.X86_64.Entry (target l s.rip .drawIV) D.sha D.disp (invokeSite l .drawIV y) D.wire.auth
  sender : ∀ {y tr}, InstalledPath l D owner g f s i j pt keys sig t y tr →
    SenderAccess l D s i j pt keys sig code (invokeSite l .drawIV y)

structure InstallStates where
  installed : Cpu
  events : List SessionPut.X86_64.Access
  rest : SenderStates

structure InstallRun (l : LinkLayout) (D : DrawPlan) (owner : SessionFind.X86_64.Authority) (g f : Copy.X86_64.Grants) (s : Cpu) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (code : Address → Prop) (t : Cpu)
    (w : InstallStates) : Prop where
  path : InstalledPath l D owner g f s i j pt keys sig t w.installed w.events
  rest : SenderRun l D s i j pt keys sig code (invokeSite l .drawIV w.installed) w.rest

noncomputable def InstallStates.observations (w : InstallStates) (l : LinkLayout)
    (i : Input) (j : Fin 32) (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray) :=
  (w.events,invokeEvents l .drawIV w.installed,
    w.rest.observations l i j pt keys sig)

end Discv5.OnWhoareyou.X86_64
