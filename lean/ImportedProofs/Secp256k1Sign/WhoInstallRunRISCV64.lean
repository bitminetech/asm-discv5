import ImportedProofs.Secp256k1Sign.WhoSenderPairRISCV64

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

variable {D : DrawPlan}

structure InstalledPath (r : Runtime layout ordinary) (D : DrawPlan) (c : PartySpace) (a : PartySpace) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (s : CPU) (m : RegisterMachine)
    (y : RegisterMachine) (tr : List SessionPut.RISCV64.Access) : Prop where
  start : PutStart r D.wire.place c i j.val pt keys sig s m
  run : SessionPut.RISCV64.Completed (target r.link r.initial.pc .install) m y tr
  result : AfterPut r i j.val keys s (projection layout y s) y
  cost : tr.length ≤ 155945

structure InstallAccess (r : Runtime layout ordinary) (D : DrawPlan) (c : PartySpace) (a : PartySpace) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (code : Addr → Prop) (s : CPU) (m : RegisterMachine) : Prop where
  free : ∀ b < 104, ¬held i (frameSP r.initial + BitVec.ofNat 64 b)
  space : RandomSpace r D.ivArea
  maps : DrawMapping layout D.wire.place D.ivArea
  write : ∀ {y tr}, InstalledPath r D c a i j pt keys sig s m y tr →
    ∀ q ∈ Segment.drawIV.operands (projection layout y s), q.permitted (projection layout y s).mem = true
  entry : ∀ {y z tr}, InstalledPath r D c a i j pt keys sig s m y tr →
    IVStart r i j.val keys s (projection layout y s) y z →
    DrawGrant D.wire.place D.ivArea D.image i (sampleEntry r.link r.initial (projection layout y s) .iv) z
  sender : ∀ {y z tr}, InstalledPath r D c a i j pt keys sig s m y tr →
    IVStart r i j.val keys s (projection layout y s) y z →
    SenderAccess r D a i j pt keys sig code (sampleEntry r.link r.initial (projection layout y s) .iv) z

structure InstallStates where
  installed : RegisterMachine
  entered : RegisterMachine
  events : List SessionPut.RISCV64.Access
  rest : SenderStates

structure InstallRun (r : Runtime layout ordinary) (D : DrawPlan) (c : PartySpace) (a : PartySpace) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (code : Addr → Prop) (s : CPU) (m : RegisterMachine)
    (w : InstallStates) : Prop where
  path : InstalledPath r D c a i j pt keys sig s m w.installed w.events
  iv : IVStart r i j.val keys s (projection layout w.installed s) w.installed w.entered
  rest : SenderRun r D a i j pt keys sig code (sampleEntry r.link r.initial (projection layout w.installed s) .iv) w.entered w.rest

noncomputable def InstallStates.observations (w : InstallStates) (r : Runtime layout ordinary) (D : DrawPlan) (a : PartySpace)
    (i : Input) (j : Fin 32) (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray) (s : CPU) :=
  (w.events,invokeEvents r .drawIV (projection layout w.installed s),
    w.rest.observations r D a i j pt keys sig (sampleEntry r.link r.initial (projection layout w.installed s) .iv))

end Discv5.OnWhoareyou.RISCV64
