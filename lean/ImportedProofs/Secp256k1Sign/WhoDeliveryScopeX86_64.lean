import ImportedProofs.Secp256k1Sign.WhoPacketScopeX86_64
import ImportedProofs.Secp256k1Sign.WhoReplyScopeX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.X86_64 (Event byteView)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (callerEnter enteredCaller entered_caller_state caller_enter_execution move move_effect)
open Crypto.P256.PointLoad.X86_64 (parentTrace Image)
open Crypto.Kzg.FrFromBytes.X86_64 (wrapperShape)
open Discv5.IDSign.X86_64 (parent_events)
open Discv5.RecordChange.X86_64 (stack_view leave_view Protected protect)
open Discv5.RecordBuild.X86_64 (parent_append Covered covered_add covered_self reported EventsSafe)
open Discv5.IDVerify.X86_64.CallerABI (returnPC Returned)
open Discv5.RequestFind.X86_64 (Authority)
open Discv5.Baseline (Address)
open Discv5.RecordBuild.Change (covers)
open Crypto.Baseline (BorrowScope)

set_option maxRecDepth 52000
set_option maxHeartbeats 5400000

variable {s t u v : Cpu} {i : Input} {l : LinkLayout} {scope : BorrowScope} {j : Nat}
    {xs : List RequestFind.X86_64.Access} {a : Authority}

open EthLibIdentity.Networking.Discv5 (SessionKeys)

variable {idx : Fin 32} {pt : Vector UInt8 33} {keys : SessionKeys} {sig : ByteArray}
    {code : Address → Prop}
attribute [local irreducible] invokeSite PacketEncode.reference IDSign.reference publicKey


theorem Sending.inside (l : LinkLayout) (x : Sending s i j t)
    (wait : waiting i = some j) (pos : t.rip = s.rip + 561) :
    bounded s i (invokeEvents l .resend t) := by
  obtain ⟨ip,_,_,_,stack,_⟩ := prepare_resend t x.live
  rw [invokeEvents,resend_decoded,resend_events _ x.live,call_events,ip,
    show (execute resendArgs t).regs.rsp = t.regs.rsp from stack,
    pos,x.stack,x.work,x.slot,← waiting_address wait]
  simp (config := {decide := true}) [-Prod.forall,bounded,contained,inRange,covered_add,covered_self,
    callInstruction,BitVec.add_assoc]

def WireStates.localEvents (w : WireStates) (l : LinkLayout) :=
  [parentTrace (block l (.test .encoded)) w.encoded] ++
  invokeEvents l .send (afterEncoding l w.encoded) ++ invokeEvents l .copyNonce w.delivery.queued ++
  invokeEvents l .resend w.delivery.copied ++ [parentTrace (block l .exit) w.delivery.scanned]

theorem Transmitted.inside {P w} (a : Transmitted l P s i idx pt keys sig code t w)
    (wait : waiting i = some idx.val) : X86_64.bounded s i (w.localEvents l) := by
  have d := a.delivered
  obtain ⟨active,pos,_⟩ := d.nonce.call.leave d.enter d.copied
  simp only [WireStates.localEvents,bounded_append]
  refine ⟨⟨⟨⟨?_,(plain_send l).inside a.packet.send.pc a.packet.send.active.stack
      a.packet.send.active.live⟩,(plain_copy_nonce l).inside d.queue.pc d.queue.active.stack d.queue.active.live⟩,
    active.inside l wait pos⟩,?_⟩
  · simpa only [X86_64.bounded,List.mem_singleton,forall_eq] using a.packet.inside
  · rw [d.result.trace]
    simpa only [X86_64.bounded,List.mem_singleton,forall_eq] using
      (restore_contained (s := s) (i := i))

def SequenceStates.localEvents (w : SequenceStates) (l : LinkLayout) (i : Input) (t : Cpu) :=
  [parentTrace (block l (.test .attach)) t] ++ recordObservations l i (checkRecord t) ++
  invokeEvents l .message w.atMessage ++ invokeEvents l .encode w.message.returned ++
  w.message.wire.localEvents l

theorem SequenceRun.inside {P w} (a : SequenceRun l P s i idx pt keys sig code t w)
    (wait : waiting i = some idx.val) : X86_64.bounded s i (w.localEvents l i t) := by
  simp only [SequenceStates.localEvents,bounded_append]
  refine ⟨⟨⟨⟨?_,a.record.inside⟩,(plain_message l).inside a.record.ready.pc a.record.ready.active.stack
      a.record.ready.active.live⟩,
    a.message.path.result.inside⟩,a.message.finish.inside wait⟩
  simpa only [X86_64.bounded,List.mem_singleton,forall_eq] using a.start.inside l

def ReplyStates.localEvents (w : ReplyStates) (l : LinkLayout) (i : Input) (t : Cpu) :=
  w.setup l t ++ w.sequence.localEvents l i w.rest.rest.rest.drawn

theorem ReplyRun.inside {R w} (a : ReplyRun l R s i idx pt keys sig code t w)
    : X86_64.bounded s i (w.localEvents l i t) := by
  exact bounded_append.mpr ⟨a.setup,a.rest.rest.rest.rest.inside a.input.pending⟩

end Discv5.OnWhoareyou.X86_64
