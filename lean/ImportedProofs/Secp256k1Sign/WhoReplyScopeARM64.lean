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


theorem AfterPut.inside (l : LinkLayout) (a : AfterPut s i j keys v t)
    (one : t.mem.canWrite ((chosenSlot i).base + 104) 8 = true)
    (two : (withCounter i t.mem).canWrite (i.layout.header.base + 32) 8 = true) :
    ARM64.bounded s i (invokeEvents l .drawIV t) := by
  unfold withCounter at two
  rw [← a.selected] at one two
  rw [← a.active.header] at two
  have x := draw_iv t one two
  have ip : (runDecoded (drawArgs .iv) t).pc = s.pc + 308 := by rw [x.1,a.pc,BitVec.add_assoc];rfl
  rw [invokeEvents,iv_arg_events _ _ one two,show block l (.args .drawIV) = drawArgs .iv from rfl,
    call_events _ _ s.pc _ ip,ip,a.pc,a.selected,a.active.header,
    show i.layout.header.base = i.layout.scratch.base + 1200 from rfl]
  simp (config := {decide := true}) [ARM64.bounded,contained,inRange,covered_add,
    linear,observation,BitVec.add_assoc]

def ReplyStates.setup (w : ReplyStates) (l : LinkLayout) (t : State) :=
  invokeEvents l .copyPoint t ++ invokeEvents l .install w.copied ++
  invokeEvents l .drawIV w.rest.installed ++ invokeEvents l .copyId w.rest.rest.drawn ++
  invokeEvents l .storeCounter w.rest.rest.copied ++ invokeEvents l .drawTail w.rest.rest.rest.stored

theorem ReplyRun.setup {R w} (a : ReplyRun l R s i idx pt keys sig code t w)
    (h : ReplyAccess l R s i idx pt keys sig code t) : ARM64.bounded s i (w.setup l t) := by
  have rights := h.next a.copied
  have path := a.rest.path
  have sender := a.rest.rest.path
  simp only [ReplyStates.setup,bounded_append]
  exact ⟨⟨⟨⟨⟨(plain_copy_point l).inside a.copied.start.ip,(plain_install l).inside a.copied.pc⟩,
    path.result.inside l (rights.first path) (rights.second path)⟩,
    (plain_copy_id l).inside sender.draw.pc⟩,(plain_store_counter l).inside sender.sent.pc⟩,
    (plain_draw_tail l).inside a.rest.rest.rest.path.tail.pc⟩

end Discv5.OnWhoareyou.ARM64
