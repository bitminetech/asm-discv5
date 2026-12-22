import ImportedProofs.Secp256k1Sign.WhoSearchFetchRISCV64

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

def sequenceBlocks (i : Input) :=
  [.test .attach] ++ (if older i then OnWhoareyou.invoke .copyRecord else []) ++
    OnWhoareyou.invoke .message ++ (OnWhoareyou.invoke .encode ++ [.test .encoded] ++ (sendBlocks ++ [.exit]))

def senderBlocks (i : Input) :=
  OnWhoareyou.invoke .copyId ++ OnWhoareyou.invoke .storeCounter ++ (OnWhoareyou.invoke .drawTail ++ sequenceBlocks i)

def answerBlocks (i : Input) :=
  OnWhoareyou.invoke .copyPoint ++ OnWhoareyou.invoke .install ++ (OnWhoareyou.invoke .drawIV ++ senderBlocks i)

theorem KdfPath.fetches {K w} (a : KdfPath r K i idx pt s m w) :
    Fetches r (OnWhoareyou.invoke .copyLocal ++ OnWhoareyou.invoke .copyRemote ++ OnWhoareyou.invoke .derive ++ [.test .derived]) (w.localEvents r K s) := by
  obtain ⟨_,_,_,_,run⟩ := a.run
  have first := a.copies.first.start.issued.fetches
  have second := a.copies.second.start.issued.fetches
  exact ((first.append second).append a.copies.issued.fetches).append
    (.single run.tested)

theorem AuthPath.fetches {H w} (a : AuthPath r H i idx pt keys s m w) :
    Fetches r (OnWhoareyou.invoke .sign ++ [.test .signed]) (w.localEvents r s) := by
  obtain ⟨_,_,_,issued,run⟩ := a.call
  exact issued.fetches.append (.single run.tested)

theorem DeliveryRun.fetches {a b actual bind out x tr}
    (d : DeliveryRun r p a b actual bind i idx pt keys sig out code s n x tr) :
    Fetches r (sendBlocks ++ [.exit]) (x.localEvents r s) := by
  obtain ⟨_,steps,_⟩ := d.result.native
  exact ((d.queue.issued.fetches.append d.queue.next.issued.fetches).append d.scan.issued.fetches).append
    (.single steps)

theorem Transmitted.fetches {P w} (a : Transmitted r P i idx pt keys sig code s m n w) :
    Fetches r (OnWhoareyou.invoke .encode ++ [.test .encoded] ++ (sendBlocks ++ [.exit])) (w.localEvents r s) :=
  (a.packet.start.issued.fetches.append
    (.single a.packet.send.test)).append a.delivered.fetches

theorem RecordPath.fetches {P c tr} (a : RecordPath r P c i idx pt keys sig s m t n tr) :
    Fetches r (if older i then OnWhoareyou.invoke .copyRecord else []) (recordObservations r i s) := by
  rw [recordObservations]
  split
  next yes =>
    obtain ⟨_,start,_⟩ := a.copy yes
    exact start.issued.fetches
  next => exact .nil

theorem SequenceRun.fetches {P a c w} (h : SequenceRun r P c a i idx pt keys sig code s m w) :
    Fetches r (sequenceBlocks i) (w.localEvents r i s) :=
  (((Fetches.single h.tested).append h.record.fetches).append
    h.message.path.issued.fetches).append h.message.finish.fetches

theorem SuffixRun.fetches {D w} (h : SuffixRun r D i idx pt keys sig code s m w) :
    Fetches r (OnWhoareyou.invoke .drawTail ++ sequenceBlocks i) (w.localEvents r i s) :=
  h.path.tail.issued.fetches.append h.rest.fetches

theorem SenderRun.fetches {D a w} (h : SenderRun r D a i idx pt keys sig code s m w) :
    Fetches r (OnWhoareyou.invoke .copyId ++ OnWhoareyou.invoke .storeCounter ++ (OnWhoareyou.invoke .drawTail ++ sequenceBlocks i)) (w.localEvents r D.wire.place a i s) :=
  (h.path.start.issued.fetches.append h.path.sent.issued.fetches).append h.rest.fetches

theorem InstallRun.fetches {D c a w} (h : InstallRun r D c a i idx pt keys sig code s m w) :
    Fetches r (OnWhoareyou.invoke .drawIV ++ senderBlocks i) (w.localEvents r D.wire.place a i s) :=
  h.iv.issued.fetches.append h.rest.fetches

theorem ReplyRun.fetches {R w} (h : ReplyRun r R i idx pt keys sig code s m w) :
    Fetches r (answerBlocks i) (w.localEvents r R i s) :=
  (h.copied.start.issued.fetches.append h.copied.issued.fetches).append h.rest.fetches

end Discv5.OnWhoareyou.RISCV64
