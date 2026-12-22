import ImportedProofs.Secp256k1Sign.WhoDeliveryScopeRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory NativeEffects)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.RecordChange.RISCV64 (projection)
open Discv5.RecordBuild.RISCV64 (wrapperObservations)
open EthLibIdentity.Networking.Discv5 (SessionKeys)

set_option maxRecDepth 54000
set_option maxHeartbeats 4400000
attribute [local irreducible] PacketEncode.reference IDSign.reference publicKey

variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {r : Runtime layout ordinary}
    {p : Placement} {m n z y : RegisterMachine} {s t : CPU} {i : Input} {j : Nat} {idx : Fin 32}
    {xs : List RequestFind.RISCV64.Access} {pt : Vector UInt8 33} {keys : SessionKeys}
    {sig : ByteArray} {code : Addr → Prop}

noncomputable def SuffixStates.localEvents (w : SuffixStates) (r : Runtime layout ordinary)
    (i : Input) (s : CPU) :=
  let stored := projection layout w.stored s
  invokeEvents r .drawTail stored ++
    w.rest.localEvents r i (projection layout w.drawn (sampleEntry r.link r.initial stored .suffix))

theorem SuffixRun.inside {D w} (h : SuffixRun r D i idx pt keys sig code s m w) :
    InScope layout (w.localEvents r i s) :=
  h.path.tail.issued.inside.append h.rest.inside

noncomputable def SenderStates.localEvents (w : SenderStates) (r : Runtime layout ordinary)
    (p : Placement) (a : PartySpace) (i : Input) (s : CPU) :=
  let drawn := projection layout w.drawn s
  let copied := senderResult r p a drawn w.copied
  invokeEvents r .copyId drawn ++ invokeEvents r .storeCounter copied ++
    w.rest.localEvents r i (counterEntry r.link r.initial copied)

theorem SenderRun.inside {D a w} (h : SenderRun r D a i idx pt keys sig code s m w) :
    InScope layout (w.localEvents r D.wire.place a i s) :=
  (h.path.start.issued.inside.append h.path.sent.issued.inside).append h.rest.inside

noncomputable def InstallStates.localEvents (w : InstallStates) (r : Runtime layout ordinary)
    (p : Placement) (a : PartySpace) (i : Input) (s : CPU) :=
  let installed := projection layout w.installed s
  invokeEvents r .drawIV installed ++
    w.rest.localEvents r p a i (sampleEntry r.link r.initial installed .iv)

theorem InstallRun.inside {D c a w} (h : InstallRun r D c a i idx pt keys sig code s m w) :
    InScope layout (w.localEvents r D.wire.place a i s) :=
  h.iv.issued.inside.append h.rest.inside

noncomputable def ReplyStates.localEvents (w : ReplyStates) (r : Runtime layout ordinary)
    (R : ReplyPlan) (i : Input) (s : CPU) :=
  let copied := pointResult r R.draw.wire.place R.point s w.copied
  invokeEvents r .copyPoint s ++ invokeEvents r .install copied ++
    w.rest.localEvents r R.draw.wire.place R.sender i (putEntry r.link r.initial copied)

theorem ReplyRun.inside {R w} (h : ReplyRun r R i idx pt keys sig code s m w) :
    InScope layout (w.localEvents r R i s) :=
  (h.copied.start.issued.inside.append h.copied.issued.inside).append h.rest.inside

end Discv5.OnWhoareyou.RISCV64
