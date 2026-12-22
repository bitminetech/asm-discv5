import ImportedProofs.Secp256k1Sign.WhoSequenceRunRISCV64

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




open Discv5.SendMessage.RISCV64 (PrefixEffect)
open Discv5.Random.RISCV64
open Discv5.PacketEncode.RISCV64 (seqPlacement)

structure DrawPlan where
  wire : WirePlan
  image : Hash.RISCV64.LinkedImage
  keyArea : DrawSpace
  ivArea : DrawSpace
  tailArea : DrawSpace
  counter : PartySpace
  record : PartySpace
  message : PartySpace

variable {D : DrawPlan}

structure SuffixPath (r : Runtime layout ordinary) (D : DrawPlan) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (s : CPU) (m : RegisterMachine)
    (y z w : RegisterMachine) (step : List StoreBE.RISCV64.Access) (tr : List Access) : Prop where
  counter : CounterStart r D.wire.place D.counter i j.val pt keys sig s m
  store : PrefixEffect (seqPlacement D.wire.place) (target r.link r.initial.pc .storeCounter) m y step
  tail : TailEntry r i j.val pt keys sig (projection layout y s) y z
  draw : Taken r D.wire.place D.tailArea D.image i j.val .suffix 336
    (sampleEntry r.link r.initial (projection layout y s) .suffix) z w tr

structure SuffixAccess (r : Runtime layout ordinary) (D : DrawPlan) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (code : Addr → Prop) (s : CPU) (m : RegisterMachine) : Prop where
  free : ∀ b < 104, ¬held i (frameSP r.initial + BitVec.ofNat 64 b)
  space : RandomSpace r D.tailArea
  maps : DrawMapping layout D.wire.place D.tailArea
  entry : ∀ {y z step}, PrefixEffect (seqPlacement D.wire.place) (target r.link r.initial.pc .storeCounter) m y step →
    TailEntry r i j.val pt keys sig (projection layout y s) y z →
    DrawGrant D.wire.place D.tailArea D.image i (sampleEntry r.link r.initial (projection layout y s) .suffix) z
  next : ∀ {y z w step tr}, SuffixPath r D i j pt keys sig s m y z w step tr →
    SequenceAccess r D.wire D.record D.message i j pt keys sig code (projection layout w (sampleEntry r.link r.initial (projection layout y s) .suffix)) w

structure SuffixStates where
  stored : RegisterMachine
  entered : RegisterMachine
  drawn : RegisterMachine
  counter : List StoreBE.RISCV64.Access
  events : List Access
  rest : SequenceStates

structure SuffixRun (r : Runtime layout ordinary) (D : DrawPlan) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (code : Addr → Prop) (s : CPU) (m : RegisterMachine)
    (w : SuffixStates) : Prop where
  path : SuffixPath r D i j pt keys sig s m
    w.stored w.entered w.drawn w.counter w.events
  rest : SequenceRun r D.wire D.record D.message i j pt keys sig code (projection layout w.drawn (sampleEntry r.link r.initial (projection layout w.stored s) .suffix)) w.drawn w.rest

noncomputable def SuffixStates.observations (w : SuffixStates) (r : Runtime layout ordinary) (D : DrawPlan)
    (i : Input) (j : Fin 32) (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray) (s : CPU) :=
  (w.counter,invokeEvents r .drawTail (projection layout w.stored s),ticks D.image (sampleEntry r.link r.initial (projection layout w.stored s) .suffix),w.events,
    w.rest.observations r D.wire i j pt keys sig (projection layout w.drawn (sampleEntry r.link r.initial (projection layout w.stored s) .suffix)))

end Discv5.OnWhoareyou.RISCV64
