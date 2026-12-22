import ImportedProofs.Secp256k1Sign.WhoNonceTextX86_64
import ImportedProofs.Secp256k1Sign.WhoDeliveryScopeX86_64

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

variable {W : Address → Prop}

set_option maxRecDepth 52000
set_option maxHeartbeats 5400000

variable {s t u v : Cpu} {i : Input} {l : LinkLayout} {scope : BorrowScope} {j : Nat}
    {xs : List RequestFind.X86_64.Access} {a : Authority}

open EthLibIdentity.Networking.Discv5 (SessionKeys)

variable {idx : Fin 32} {pt : Vector UInt8 33} {keys : SessionKeys} {sig : ByteArray}
    {code : Address → Prop}
attribute [local irreducible] invokeSite PacketEncode.reference IDSign.reference publicKey


structure CallerAccess (W : Address → Prop) (l : LinkLayout) (s : Cpu) (i : Input) (code : Address → Prop)
    : Prop extends TextLoans W l s i, SendSeparate W s where
  loan : ∀ q, W q → code q
  exit : canonical (s.rip + 593) = true

abbrev TextAccess (l : LinkLayout) (s : Cpu) (i : Input) (code : Address → Prop) :=
  CallerAccess (textByte s) l s i code

def WireStates.visits (w : WireStates) (l : LinkLayout) : Visits :=
  [(.test .encoded,w.encoded)] ++ callVisits l .send (afterEncoding l w.encoded) ++
  callVisits l .copyNonce w.delivery.queued ++ callVisits l .resend w.delivery.copied ++
  [(.exit,w.delivery.scanned)]

theorem Transmitted.loaded {P w} (a : Transmitted l P s i idx pt keys sig code t w)
    (h : CallerAccess W l s i code) (text : Retains W s t) : Loaded W s (w.visits l) := by
  have d := a.delivered
  obtain ⟨check,ready⟩ := a.packet.loaded h.loan text h.exit
  obtain ⟨send,called⟩ := (plain_send l).loaded a.packet.send.pc
    a.packet.send.active.stack a.packet.send.active.live h.toTextLoans ready
  have sent := d.issued.text d.rights d.queue h.toTextLoans h.toSendSeparate called
  obtain ⟨copy,nonce⟩ := (plain_copy_nonce l).loaded d.queue.pc
    d.queue.active.stack d.queue.active.live h.toTextLoans sent
  obtain ⟨stamp,start⟩ := d.nonce.loaded d.enter d.copied d.issued.valid h.toTextLoans nonce
  obtain ⟨c,g,_,run,_⟩ := d.run
  have final := (g.env.complete.2 _ _ run).2
  refine (((check.append send).append copy).append stamp).append
    (Loaded.single (b := .exit) d.result.position (start.update ?_))
  · exact fun q hit => final.text g.env.origin q (.inl (h.loan q hit))


def SequenceStates.visits (w : SequenceStates) (l : LinkLayout) (i : Input) (t : Cpu) : Visits :=
  [(.test .attach,t)] ++ recordVisits l i (checkRecord t) ++ callVisits l .message w.atMessage ++
  callVisits l .encode w.message.returned ++ w.message.wire.visits l

theorem SequenceRun.loaded {P w} (a : SequenceRun l P s i idx pt keys sig code t w)
    (h : CallerAccess W l s i code) (text : Retains W s t) : Loaded W s (w.visits l i t) := by
  have check := Loaded.single (b := .test .attach) a.start.pc text
  have next := a.start.text a.compare h.toTextLoans text
  obtain ⟨record,ready⟩ := a.record.loaded h.toTextLoans next
  obtain ⟨message,returned⟩ := a.message.path.loaded h.toTextLoans ready
  obtain ⟨encode,called⟩ := a.message.path.result.loaded h.toTextLoans returned
  exact (((check.append record).append message).append encode).append
    (a.message.finish.loaded h called)

def ReplyStates.visits (w : ReplyStates) (l : LinkLayout) (i : Input) (t : Cpu) : Visits :=
  w.setupVisits l t ++ w.sequence.visits l i w.rest.rest.rest.drawn

theorem ReplyRun.loaded {R w} (a : ReplyRun l R s i idx pt keys sig code t w)
    (o : ReplyAccess l R s i idx pt keys sig code t)
    (h : CallerAccess W l s i code) (text : Retains W s t) : Loaded W s (w.visits l i t) := by
  obtain ⟨setup,ready⟩ := a.setup_loaded o h.toTextLoans text
  exact setup.append (a.rest.rest.rest.rest.loaded h ready)

end Discv5.OnWhoareyou.X86_64
