import ImportedProofs.Secp256k1Sign.WhoNonceTextARM64
import ImportedProofs.Secp256k1Sign.WhoDeliveryScopeARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.RecordBuild.Change (covers)
open Discv5.RecordBuild.ARM64 (Covered covered_add covered_self Allowed observation EventsSafe)
open Discv5.RecordChange.ARM64 (Protected protect linear)
open Crypto.HMACSHA256.ARM64 (decodedEvents frameEnterEvents frameReturnEvents)
open Crypto.Baseline (BorrowScope)

variable {W : Address → Prop}

set_option maxRecDepth 49000
set_option maxHeartbeats 3700000

variable {s t u v : State} {i : Input} {l : LinkLayout} {scope : BorrowScope} {j : Nat}
    {xs : List RequestFind.ARM64.Access}

open EthLibIdentity.Networking.Discv5 (SessionKeys)

variable {idx : Fin 32} {pt : Vector UInt8 33} {keys : SessionKeys} {sig : ByteArray}
    {code : Address → Prop}
attribute [local irreducible] invokeSite PacketEncode.reference IDSign.reference publicKey


structure CallerAccess (W : Address → Prop) (l : LinkLayout) (s : State) (i : Input) (code : Address → Prop)
    : Prop extends TextLoans W l s i, SendSeparate W s where
  loan : ∀ q, W q → code q

structure TextAccess (l : LinkLayout) (s : State) (i : Input) (code : Address → Prop)
    : Prop extends TextLoans (textByte s) l s i, SendSeparate (textByte s) s where
  loan : ∀ q, textByte s q → code q
  image : Installed l s.pc s

def WireStates.visits (w : WireStates) (l : LinkLayout) : Visits :=
  [(.test .encoded,w.encoded)] ++ enter l .send (afterEncoding l w.encoded) ++
  enter l .copyNonce w.delivery.queued ++ enter l .resend w.delivery.copied ++
  [(.exit,w.delivery.scanned)]

theorem Transmitted.located {P w} (a : Transmitted l P s i idx pt keys sig code t w)
    (h : CallerAccess W l s i code) (text : ReadableFrame W s t) : Located W s (w.visits l) := by
  have d := a.delivered
  obtain ⟨check,ready⟩ := a.packet.located h.loan text
  obtain ⟨send,called⟩ := (plain_send l).located a.packet.send.pc ready
  have sent := d.issued.installed d.rights d.queue h.toTextLoans h.toSendSeparate called
  obtain ⟨copy,nonce⟩ := (plain_copy_nonce l).located d.queue.pc sent
  obtain ⟨stamp,start⟩ := d.nonce.located d.enter d.copied d.stamp d.issued.valid h.toTextLoans nonce
  obtain ⟨c,g,_,run,_⟩ := d.run
  have final := (g.env.complete.2 _ _ run).2
  refine (((check.append send).append copy).append stamp).append
    (Located.single (b := .exit) d.result.position (start.frame ?_ ?_))
  · exact fun q hit => final.text g.env.origin q (.inl (h.loan q hit))
  · exact fun q hit => g.permissions run q (.inl (h.loan q hit))

def SequenceStates.visits (w : SequenceStates) (l : LinkLayout) (i : Input) (t : State) : Visits :=
  [(.test .attach,t)] ++ recordVisits l i (checkRecord t) ++ enter l .message w.atMessage ++
  enter l .encode w.message.returned ++ w.message.wire.visits l

theorem SequenceRun.located {P w} (a : SequenceRun l P s i idx pt keys sig code t w)
    (o : SequenceAccess l P s i idx pt keys sig code t)
    (h : CallerAccess W l s i code) (text : Retains W s t) : Located W s (w.visits l i t) := by
  have check := Loaded.single (b := .test .attach) a.start.pc text
  have next := a.start.text a.compare h.toTextLoans text
  obtain ⟨record,ready⟩ := a.record.loaded h.toTextLoans next
  obtain ⟨message,returned⟩ := a.message.path.loaded h.toTextLoans ready
  have grant := (o.record.send a.record).encode a.message.path
  obtain ⟨encode,called⟩ := a.message.path.result.loaded grant h.toTextLoans returned
  exact ((((check.append record).append message).append encode).located).append
    (a.message.finish.located h (called.readable))

def ReplyStates.visits (w : ReplyStates) (l : LinkLayout) (i : Input) (t : State) : Visits :=
  w.setupVisits l t ++ w.sequence.visits l i w.rest.rest.rest.drawn

theorem ReplyRun.located {R w} (a : ReplyRun l R s i idx pt keys sig code t w)
    (o : ReplyAccess l R s i idx pt keys sig code t)
    (h : CallerAccess W l s i code) (text : Retains W s t) : Located W s (w.visits l i t) := by
  have sender := (o.next a.copied).sender a.rest.path
  have suffix := sender.next a.rest.rest.path
  have seq := suffix.next a.rest.rest.rest.path
  obtain ⟨setup,ready⟩ := a.setup_loaded o h.toTextLoans text
  exact (setup.located).append (a.rest.rest.rest.rest.located seq h ready)

end Discv5.OnWhoareyou.ARM64
