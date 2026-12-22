import ImportedProofs.Secp256k1Sign.WhoSearchScopeRISCV64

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

noncomputable def KdfStates.localEvents (w : KdfStates) (r : Runtime layout ordinary)
    (K : HandshakePlan) (s : CPU) :=
  identityEvents r K.auth.reply.draw.wire.place K.identities s w.first w.second ++
    [wrapperObservations (projection layout w.out (deriveEntry r.link r.initial
      (both r K.auth.reply.draw.wire.place K.identities s w.first w.second))) (block r.link (.test .derived))]

noncomputable def AuthStates.localEvents (w : AuthStates) (r : Runtime layout ordinary) (s : CPU) :=
  invokeEvents r .sign s ++
    [wrapperObservations (projection layout w.out (invoke r .sign .sign s)) (block r.link (.test .signed))]

theorem KdfPath.inside {K w} (a : KdfPath r K i idx pt s m w) :
    InScope layout (w.localEvents r K s) := by
  obtain ⟨_,_,_,_,run⟩ := a.run
  have first := a.copies.first.start.issued.inside
  have second := a.copies.second.start.issued.inside
  exact ((first.append second).append a.copies.issued.inside).append
    (.single (ScheduledLocal.within run.tested))

theorem AuthPath.inside {H w} (a : AuthPath r H i idx pt keys s m w) :
    InScope layout (w.localEvents r s) := by
  obtain ⟨_,_,_,issued,run⟩ := a.call
  exact issued.inside.append (.single (ScheduledLocal.within run.tested))

end Discv5.OnWhoareyou.RISCV64
