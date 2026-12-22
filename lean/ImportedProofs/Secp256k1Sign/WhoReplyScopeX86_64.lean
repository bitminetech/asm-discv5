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


theorem AfterPut.inside (l : LinkLayout) (a : AfterPut s i j keys v t)
    : bounded s i (invokeEvents l .drawIV t) := by
  have x := draw_iv t a.active.live
  have stack : (execute (drawArgs .iv) t).regs.rsp = t.regs.rsp := x.2.2.2.1
  rw [invokeEvents,iv_arg_events _ _ a.active.live,
    show block l (.args .drawIV) = drawArgs .iv from rfl,call_events,
    x.1,stack,a.pc,a.active.stack,a.selected,a.active.header,
    show i.layout.header.base = i.layout.scratch.base + 1200 from rfl]
  simp (config := {decide := true}) [-Prod.forall,bounded,contained,inRange,covered_add,covered_self,
    move,callInstruction,BitVec.add_assoc]

def ReplyStates.setup (w : ReplyStates) (l : LinkLayout) (t : Cpu) :=
  invokeEvents l .copyPoint t ++ invokeEvents l .install w.copied ++
  invokeEvents l .drawIV w.rest.installed ++ invokeEvents l .copyId w.rest.rest.drawn ++
  invokeEvents l .storeCounter w.rest.rest.copied ++ invokeEvents l .drawTail w.rest.rest.rest.stored

theorem ReplyRun.setup {R w} (a : ReplyRun l R s i idx pt keys sig code t w)
    : X86_64.bounded s i (w.setup l t) := by
  have p := a.copied
  have tail := a.rest.rest.rest.path.tail
  have path := a.rest.path
  have sender := a.rest.rest.path
  simp only [ReplyStates.setup,bounded_append]
  exact ⟨⟨⟨⟨⟨(plain_copy_point l).inside p.start.ip p.start.signed.active.stack p.start.signed.active.live,
    (plain_install l).inside p.pc p.next.stack p.next.live⟩,path.result.inside l⟩,
    (plain_copy_id l).inside sender.draw.pc sender.draw.active.stack sender.draw.active.live⟩,
    (plain_store_counter l).inside sender.sent.pc sender.sent.next.stack sender.sent.next.live⟩,
    (plain_draw_tail l).inside tail.pc tail.active.stack tail.active.live⟩

end Discv5.OnWhoareyou.X86_64
