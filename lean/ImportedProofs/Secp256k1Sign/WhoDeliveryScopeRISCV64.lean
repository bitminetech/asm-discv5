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

noncomputable def DeliveryStates.localEvents (x : DeliveryStates) (r : Runtime layout ordinary) (s : CPU) :=
  let u := stampCPU r s x.queued x.copied
  invokeEvents r .send (encodedTest.step s) ++ invokeEvents r .copyNonce (queueCPU r s x.queued) ++
    invokeEvents r .resend u ++ [wrapperObservations (scanEnd r u x.scanned) (block r.link .exit)]

theorem DeliveryRun.inside {a b actual bind out x tr}
    (d : DeliveryRun r p a b actual bind i idx pt keys sig out code s n x tr) :
    InScope layout (x.localEvents r s) := by
  obtain ⟨_,steps,_⟩ := d.result.native
  exact ((d.queue.issued.inside.append d.queue.next.issued.inside).append d.scan.issued.inside).append
    (.single (ScheduledLocal.within steps))

noncomputable def WireStates.localEvents (w : WireStates) (r : Runtime layout ordinary) (s : CPU) :=
  let enc := projection layout w.encoded (encoderEntry r.link r.initial s)
  invokeEvents r .encode s ++ [wrapperObservations enc (block r.link (.test .encoded))] ++
    w.delivery.localEvents r enc

theorem Transmitted.inside {P w} (a : Transmitted r P i idx pt keys sig code s m n w) :
    InScope layout (w.localEvents r s) :=
  (a.packet.start.issued.inside.append
    (.single (ScheduledLocal.within a.packet.send.test))).append a.delivered.inside

theorem RecordPath.inside {P c tr} (a : RecordPath r P c i idx pt keys sig s m t n tr) :
    InScope layout (recordObservations r i s) := by
  rw [recordObservations]
  split
  next yes =>
    obtain ⟨_,start,_⟩ := a.copy yes
    exact start.issued.inside
  next => simp [InScope]

noncomputable def SequenceStates.localEvents (w : SequenceStates) (r : Runtime layout ordinary)
    (i : Input) (s : CPU) :=
  let body := projection layout w.message.returned (invoke r .message .message w.atMessage)
  [wrapperObservations s (block r.link (.test .attach))] ++ recordObservations r i (checkRecord s) ++
    invokeEvents r .message w.atMessage ++ w.message.wire.localEvents r body

theorem SequenceRun.inside {P a c w} (h : SequenceRun r P c a i idx pt keys sig code s m w) :
    InScope layout (w.localEvents r i s) :=
  (((InScope.single (ScheduledLocal.within h.tested)).append h.record.inside).append
    h.message.path.issued.inside).append h.message.finish.inside

end Discv5.OnWhoareyou.RISCV64
