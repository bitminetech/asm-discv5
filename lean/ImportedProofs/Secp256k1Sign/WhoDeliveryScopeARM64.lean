import ImportedProofs.Secp256k1Sign.WhoPacketScopeARM64
import ImportedProofs.Secp256k1Sign.WhoReplyScopeARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.RecordBuild.Change (covers)
open Discv5.RecordBuild.ARM64 (Covered covered_add covered_self Allowed observation EventsSafe)
open Discv5.RecordChange.ARM64 (Protected protect linear)
open Crypto.HMACSHA256.ARM64 (decodedEvents frameEnterEvents frameReturnEvents)
open Crypto.Baseline (BorrowScope)

set_option maxRecDepth 49000
set_option maxHeartbeats 3700000

variable {s t u v : State} {i : Input} {l : LinkLayout} {scope : BorrowScope} {j : Nat}
    {xs : List RequestFind.ARM64.Access}

open EthLibIdentity.Networking.Discv5 (SessionKeys)

variable {idx : Fin 32} {pt : Vector UInt8 33} {keys : SessionKeys} {sig : ByteArray}
    {code : Address → Prop}
attribute [local irreducible] invokeSite PacketEncode.reference IDSign.reference publicKey


theorem Sending.inside (l : LinkLayout) (x : Sending s i j t)
    (wait : waiting i = some j) (pos : t.pc = s.pc + 524) (a : StampAccess t) :
    bounded s i (invokeEvents l .resend t) := by
  have ip := (prepare_resend t a.access0 a.access1 a.access2).1
  have first : (runDecoded resendArgs t).pc = s.pc + 552 := by rw [ip,pos,BitVec.add_assoc];rfl
  rw [invokeEvents,resend_decoded,resend_events _ a,call_events _ _ s.pc _ first,first,
    pos,x.work,x.slot,← waiting_address wait]
  simp (config := {decide := true}) [bounded,contained,inRange,covered_add,
    linear,observation,BitVec.add_assoc]

def WireStates.localEvents (w : WireStates) (l : LinkLayout) :=
  [decodedEvents (block l (.test .encoded)) w.encoded] ++
  invokeEvents l .send (afterEncoding l w.encoded) ++ invokeEvents l .copyNonce w.delivery.queued ++
  invokeEvents l .resend w.delivery.copied ++ [decodedEvents (block l .exit) w.delivery.scanned]

theorem Transmitted.inside {P w} (a : Transmitted l P s i idx pt keys sig code t w)
    (wait : waiting i = some idx.val) : ARM64.bounded s i (w.localEvents l) := by
  have d := a.delivered
  obtain ⟨active,pos,_⟩ := d.nonce.call.leave d.enter d.copied
  simp only [WireStates.localEvents,bounded_append]
  refine ⟨⟨⟨⟨?_,(plain_send l).inside a.packet.send.pc⟩,(plain_copy_nonce l).inside d.queue.pc⟩,
    active.inside l wait pos d.stamp⟩,?_⟩
  · simpa only [ARM64.bounded,List.mem_singleton,forall_eq] using a.packet.inside
  · rw [d.result.trace]
    simpa only [ARM64.bounded,List.mem_singleton,forall_eq] using
      (restore_contained (s := s) (i := i) (s.readReg64 .lr))

def SequenceStates.localEvents (w : SequenceStates) (l : LinkLayout) (i : Input) (t : State) :=
  [decodedEvents (block l (.test .attach)) t] ++ recordObservations l i (checkRecord t) ++
  invokeEvents l .message w.atMessage ++ invokeEvents l .encode w.message.returned ++
  w.message.wire.localEvents l

theorem SequenceRun.inside {P w} (a : SequenceRun l P s i idx pt keys sig code t w)
    (h : SequenceAccess l P s i idx pt keys sig code t)
    (wait : waiting i = some idx.val) : ARM64.bounded s i (w.localEvents l i t) := by
  have encode := (h.record.send a.record).encode a.message.path
  simp only [SequenceStates.localEvents,bounded_append]
  refine ⟨⟨⟨⟨?_,a.record.inside⟩,(plain_message l).inside a.record.ready.pc⟩,
    a.message.path.result.inside encode⟩,a.message.finish.inside wait⟩
  simpa only [ARM64.bounded,List.mem_singleton,forall_eq] using a.start.inside l a.compare

def ReplyStates.localEvents (w : ReplyStates) (l : LinkLayout) (i : Input) (t : State) :=
  w.setup l t ++ w.sequence.localEvents l i w.rest.rest.rest.drawn

theorem ReplyRun.inside {R w} (a : ReplyRun l R s i idx pt keys sig code t w)
    (h : ReplyAccess l R s i idx pt keys sig code t) : ARM64.bounded s i (w.localEvents l i t) := by
  have sender := (h.next a.copied).sender a.rest.path
  have suffix := sender.next a.rest.rest.path
  have seq := suffix.next a.rest.rest.rest.path
  exact bounded_append.mpr ⟨a.setup h,a.rest.rest.rest.rest.inside seq a.input.pending⟩

end Discv5.OnWhoareyou.ARM64
