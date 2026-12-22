import ImportedProofs.Secp256k1Sign.WhoSuffixPairRISCV64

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

open Discv5.PacketEncode.RISCV64 (translation seqPlacement)

structure StoreRights (r : Runtime layout ordinary) (p : Placement) (a : PartySpace)
    (i : Input) (m : RegisterMachine) : Prop where
  map : translation p a.seen a.owned = layout
  ram : p.ordinary = ordinary
  visible : ∀ q, held i q → a.seen q
  unique : ∀ x, held i x → ∀ y, i.layout.scratch.Contains y → p.physical x = p.physical y → x = y
  clear : CopyClear p r.initial i (SendMessage.Layout.atOffset i.layout.scratch 1216 4)
  entry : StoreBE.RISCV64.Entry (seqPlacement p) (target r.link r.initial.pc .storeCounter) m

structure SenderPath (r : Runtime layout ordinary) (D : DrawPlan) (a : PartySpace) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (s : CPU) (m : RegisterMachine)
    (y z w n : RegisterMachine) (tr : List Access) (es : List Copy.RISCV64.Access) : Prop where
  draw : Taken r D.wire.place D.ivArea D.image i j.val .iv 296 s m y tr
  data : ReadyIV i pt keys sig (ramView D.wire.place m)
  start : SenderStart r D.wire.place i j.val pt keys sig (projection layout y s) y z
  rights : SenderRights r D.wire.place a i z
  sent : AtCounter r D.wire.place a i j.val pt keys sig (projection layout y s) y z w n es
  cost : es.length = 226

structure SenderAccess (r : Runtime layout ordinary) (D : DrawPlan) (a : PartySpace) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (code : Addr → Prop) (s : CPU) (m : RegisterMachine) : Prop where
  entry : ∀ {y z tr}, Taken r D.wire.place D.ivArea D.image i j.val .iv 296 s m y tr →
    SenderStart r D.wire.place i j.val pt keys sig (projection layout y s) y z → SenderRights r D.wire.place a i z
  store : ∀ {y z w n tr es}, SenderPath r D a i j pt keys sig s m y z w n tr es →
    StoreRights r D.wire.place D.counter i n
  next : ∀ {y z w n tr es}, SenderPath r D a i j pt keys sig s m y z w n tr es →
    SuffixAccess r D i j pt keys sig code (counterEntry r.link r.initial (senderResult r D.wire.place a (projection layout y s) w)) n

structure SenderStates where
  drawn : RegisterMachine
  sender : RegisterMachine
  counter : RegisterMachine
  copied : RegisterMachine
  events : List Access
  copy : List Copy.RISCV64.Access
  rest : SuffixStates

structure SenderRun (r : Runtime layout ordinary) (D : DrawPlan) (a : PartySpace) (i : Input) (j : Fin 32)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (code : Addr → Prop) (s : CPU) (m : RegisterMachine)
    (w : SenderStates) : Prop where
  path : SenderPath r D a i j pt keys sig s m
    w.drawn w.sender w.copied w.counter w.events w.copy
  rest : SuffixRun r D i j pt keys sig code (counterEntry r.link r.initial (senderResult r D.wire.place a (projection layout w.drawn s) w.copied)) w.counter w.rest

noncomputable def SenderStates.observations (w : SenderStates) (r : Runtime layout ordinary) (D : DrawPlan) (a : PartySpace)
    (i : Input) (j : Fin 32) (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray) (s : CPU) :=
  (Random.RISCV64.ticks D.image s,w.events,invokeEvents r .copyId (projection layout w.drawn s),w.copy,
    invokeEvents r .storeCounter (senderResult r D.wire.place a (projection layout w.drawn s) w.copied),
    w.rest.observations r D i j pt keys sig (counterEntry r.link r.initial (senderResult r D.wire.place a (projection layout w.drawn s) w.copied)))

end Discv5.OnWhoareyou.RISCV64
