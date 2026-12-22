import ImportedProofs.Secp256k1Sign.WhoPlainScopeX86_64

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


theorem AtSequence.inside (l : LinkLayout) (h : AtSequence s i j pt keys sig t) :
    contained s i (parentTrace (block l (.test .attach)) t) := by
  obtain ⟨ip,live,_,_,_,_,_,state,_⟩ := prepare_attach t h.active.live
  rw [show block l (.test .attach) = attachArgs ++ sequenceTest from rfl,
    parent_append,descriptor_events t h.active.live,sequence_events _ live,ip,
    show (execute attachArgs t).regs.rbp = t.regs.rbp from state,
    h.pc,h.active.header,h.active.state,h.active.work,
    show i.layout.header.base = i.layout.scratch.base + 1200 from rfl]
  simp (config := {decide := true}) [-Prod.forall,contained,inRange,covered_add,
    compareSequence,BitVec.add_assoc]

theorem RecordPath.inside {g tr} (h : RecordPath l g s i idx pt keys sig t v tr) :
    bounded s i (recordObservations l i t) := by
  rw [recordObservations]
  split
  next yes =>
    have x := (h.copy yes).1
    obtain ⟨ip,_,_,_,stack,_⟩ := prepare_copy_record t x.choice.active.live
    rw [invokeEvents,copy_record_decoded,record_arg_events _ x.choice.active.live,
      call_events,ip,show (execute copyRecordArgs t).regs.rsp = t.regs.rsp from stack,
      x.choice.older_pc x.yes,x.choice.active.stack,x.choice.active.header,x.choice.active.state,
      show i.layout.header.base = i.layout.scratch.base + 1200 from rfl]
    simp (config := {decide := true}) [-Prod.forall,bounded,contained,inRange,covered_add,covered_self,
      callInstruction,BitVec.add_assoc]
  next => simp [bounded]

theorem AfterMessage.inside {tr} (x : AfterMessage l s i j pt keys sig v t tr) :
    bounded s i (invokeEvents l .encode t) := by
  obtain ⟨ip,_,_,_,stack,_⟩ := prepare_encode t x.active.live
  rw [invokeEvents,encode_decoded,encoder_events _ x.active.live,call_events,ip,
    show (execute encodeArgs t).regs.rsp = t.regs.rsp from stack,
    x.pc,x.active.stack,x.active.work]
  simp (config := {decide := true}) [-Prod.forall,bounded,contained,inRange,covered_add,covered_self,
    move,callInstruction,BitVec.add_assoc]

theorem EncodedPacket.inside {P tr} (h : EncodedPacket l P s i idx pt keys sig code t tr v) :
    contained s i (parentTrace (block l (.test .encoded)) v) := by
  obtain ⟨peer,tick,run⟩ := h.execute
  have restore := _root_.X86_64.discv5_packet_encode.equal.abi _ _ _ _ _ _ _ _ peer tick t h.rights tr v run
  rw [encoded_events _ _ restore.2.2.1,show v.rip = s.rip + 525 from restore.1.trans h.start.call.back]
  simp (config := {decide := true}) [-Prod.forall,contained,checkStatus,covered_add,BitVec.add_assoc]

end Discv5.OnWhoareyou.X86_64
