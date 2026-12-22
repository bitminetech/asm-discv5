import ImportedProofs.Secp256k1Sign.WhoInstallPairRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.RecordChange.RISCV64 (projection)
open Discv5.RecordBuild.RISCV64 (wrapperObservations)
open Discv5.PacketEncode.RISCV64 (ramView)
open EthLibIdentity.Networking.Discv5 (SessionKeys)

set_option maxRecDepth 54000
set_option maxHeartbeats 5300000
attribute [local irreducible] PacketEncode.reference IDSign.reference publicKey

variable {layout other : TranslatedMemory} {ordinary memory : Addr → Prop}
    {r : Runtime layout ordinary} {d : Runtime other memory} {p : Placement}
    {m n m' n' : RegisterMachine} {s t : CPU} {i k : Input} {j : Fin 32}
    {pt qt : Vector UInt8 33} {keys keys' : SessionKeys} {sig sig' : ByteArray}
    {code : Addr → Prop} {actual : Nat} {bind : Fin 32 → SendMessage.RISCV64.Binding}
    {a b c e : PartySpace}

open Discv5.PacketEncode.RISCV64 (translation)
open Discv5.Reseed.RISCV64 (PeerWrite)

structure ReplyPlan where
  draw : DrawPlan
  point : PartySpace
  put : PartySpace
  sender : PartySpace

variable {R : ReplyPlan}

structure ReplyAccess (r : Runtime layout ordinary) (R : ReplyPlan) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (code : Addr → Prop) (s : CPU) (m : RegisterMachine) : Prop where
  point : ∀ {z}, OfferStart r i j.val pt keys sig s m z → PointRights r R.draw.wire.place R.point i z
  put : ∀ {z y w tr}, AtPut r R.draw.wire.place R.point i j.val pt keys sig s m z y w tr →
    PutRights r R.draw.wire.place R.put i w
  next : ∀ {z y w tr}, AtPut r R.draw.wire.place R.point i j.val pt keys sig s m z y w tr →
    InstallAccess r R.draw R.put R.sender i j pt keys sig code (putEntry r.link r.initial (pointResult r R.draw.wire.place R.point s y)) w

structure ReplyStates where
  entered : RegisterMachine
  install : RegisterMachine
  copied : RegisterMachine
  events : List Copy.RISCV64.Access
  rest : InstallStates

structure ReplyRun (r : Runtime layout ordinary) (R : ReplyPlan) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (code : Addr → Prop) (s : CPU) (m : RegisterMachine)
    (w : ReplyStates) : Prop where
  input : DeliveryInput i j pt keys sig code
  live : Running r m s
  rights : PointRights r R.draw.wire.place R.point i w.entered
  copied : AtPut r R.draw.wire.place R.point i j.val pt keys sig s m w.entered w.copied w.install w.events
  cost : w.events.length = 233
  rest : InstallRun r R.draw R.put R.sender i j pt keys sig code (putEntry r.link r.initial (pointResult r R.draw.wire.place R.point s w.copied)) w.install w.rest

def ReplyStates.sequence (w : ReplyStates) := w.rest.rest.rest.rest

noncomputable def ReplyStates.observations (w : ReplyStates) (r : Runtime layout ordinary) (R : ReplyPlan)
    (i : Input) (j : Fin 32) (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (s : CPU) :=
  (invokeEvents r .copyPoint s,w.events,invokeEvents r .install (pointResult r R.draw.wire.place R.point s w.copied),
    w.rest.observations r R.draw R.sender i j pt keys sig (putEntry r.link r.initial (pointResult r R.draw.wire.place R.point s w.copied)))

end Discv5.OnWhoareyou.RISCV64
