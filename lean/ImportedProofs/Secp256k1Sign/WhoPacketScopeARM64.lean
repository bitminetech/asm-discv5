import ImportedProofs.Secp256k1Sign.WhoPlainScopeARM64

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


open Crypto.HMACSHA256.ARM64 (decodedEvents_append)

theorem AtSequence.inside (l : LinkLayout) (a : AtSequence s i j pt keys sig t)
    (g : CompareAccess t) : contained s i (decodedEvents (block l (.test .attach)) t) := by
  have x := prepare_attach t g.access0 g.access1 g.access2 g.access3 g.access4
  rw [show block l (.test .attach) = attachArgs ++ sequenceTest from rfl,
    decodedEvents_append,descriptor_events t g,sequence_events,x.1,a.pc,a.active.header,
    a.active.state,a.active.work,show i.layout.header.base = i.layout.scratch.base + 1200 from rfl]
  simp (config := {decide := true}) [contained,inRange,covered_add,
    linear,observation,BitVec.add_assoc]

theorem RecordPath.inside {tr} (a : RecordPath l s i idx pt keys sig t v tr) :
    bounded s i (recordObservations l i t) := by
  rw [recordObservations]
  split
  next yes =>
    have x := (a.copy yes).1
    have ip := (prepare_copy_record t x.read x.write).1
    have first : (runDecoded copyRecordArgs t).pc = s.pc + 416 := by
      rw [ip,x.choice.older_pc x.yes,BitVec.add_assoc];rfl
    rw [invokeEvents,copy_record_decoded,record_arg_events _ x.read x.write,
      call_events _ _ s.pc _ first,first,x.choice.older_pc x.yes,x.choice.active.header,
      x.choice.active.state,show i.layout.header.base = i.layout.scratch.base + 1200 from rfl]
    simp (config := {decide := true}) [bounded,contained,inRange,covered_add,
      linear,observation,BitVec.add_assoc]
  next => simp [bounded]

theorem AfterMessage.inside {tr} (x : AfterMessage l s i j pt keys sig v t tr)
    (a : EncodeAccess t) : bounded s i (invokeEvents l .encode t) := by
  have ip := (prepare_encode t a.access0 a.access1 a.access2).1
  have first : (runDecoded encodeArgs t).pc = s.pc + 488 := by rw [ip,x.pc,BitVec.add_assoc];rfl
  rw [invokeEvents,encode_decoded,encoder_events _ a,call_events _ _ s.pc _ first,first,
    x.pc,x.active.work]
  simp (config := {decide := true}) [bounded,contained,inRange,covered_add,
    linear,observation,BitVec.add_assoc]

theorem EncodedPacket.inside {P tr} (a : EncodedPacket l P s i idx pt keys sig code t tr v) :
    contained s i (decodedEvents (block l (.test .encoded)) v) := by
  obtain ⟨peer,tick,run⟩ := a.execute
  have restore := _root_.ARM64.discv5_packet_encode.equal.abi _ _ _ _ _ _ peer tick t a.rights tr v run
  rw [encoded_events,show v.pc = s.pc + 492 from restore.1.trans a.start.call.back]
  simp (config := {decide := true}) [contained,observation,covered_add]

end Discv5.OnWhoareyou.ARM64
