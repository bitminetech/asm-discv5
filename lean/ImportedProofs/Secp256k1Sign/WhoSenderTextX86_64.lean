import ImportedProofs.Secp256k1Sign.WhoInstallTextX86_64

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


open Discv5.SendMessage (Within offset_within)
open Discv5.SendMessage.Layout (atOffset)
open Discv5.StoreBE.X86_64 (output)

theorem SenderPath.loaded {D tr es} (a : SenderPath l D s i idx pt keys sig t u v tr es)
    (h : TextLoans W l s i) (text : Retains W s t) :
    Loaded W s (callVisits l .copyId u ++ callVisits l .storeCounter v) ∧ Retains W s (invokeSite l .storeCounter v) := by
  have valid := a.draw.kept.valid
  have room := valid.room
  have dst : Within i.layout.outgoingId i.layout.scratch :=
    offset_within (off := 1240) (n := 32) valid.scratch.1 (by omega) (by decide)
  obtain ⟨first,call⟩ := (plain_copy_id l).loaded a.draw.pc a.draw.active.stack a.draw.active.live h (a.draw.text h text)
  have next := call.copy (dst := i.layout.outgoingId) a.start.entry a.sent.run
    a.start.call.dst (by rw [a.start.call.len];rfl) dst.1 (fun q hit seen => (h.separate q hit).held (.inr (dst.2 _ seen)))
  obtain ⟨second,entered⟩ := (plain_store_counter l).loaded a.sent.pc a.sent.next.stack a.sent.next.live h next
  exact ⟨first.append second,entered⟩

theorem SuffixPath.loaded {D step tr} (a : SuffixPath l D s i idx pt keys sig t u v step tr)
    (h : TextLoans W l s i) (text : Retains W s t) :
    Loaded W s (callVisits l .drawTail u) ∧ Retains W s v := by
  have valid := a.counter.kept.valid
  have room := valid.room
  have dst : Within (atOffset i.layout.scratch 1216 4) i.layout.scratch :=
    offset_within (off := 1216) (n := 4) valid.scratch.1 (by omega) (by decide)
  have stored : Retains W s u := by
    apply text.next
    intro q hit
    apply a.store.frame
    change ¬ (Discv5.Baseline.Region.mk t.regs.rdi ((output t).size)).Contains q
    rw [a.counter.call.dst,a.store.width]
    exact fun seen => (h.separate q hit).held (.inr (dst.2 _ seen))
  obtain ⟨first,entry⟩ := (plain_draw_tail l).loaded a.tail.pc a.tail.active.stack a.tail.active.live h stored
  exact ⟨first,a.draw.text h entry⟩

def ReplyStates.setupVisits (w : ReplyStates) (l : LinkLayout) (t : Cpu) :=
  (callVisits l .copyPoint t ++ callVisits l .install w.copied) ++ callVisits l .drawIV w.rest.installed ++
    (callVisits l .copyId w.rest.rest.drawn ++ callVisits l .storeCounter w.rest.rest.copied) ++
    callVisits l .drawTail w.rest.rest.rest.stored

theorem ReplyRun.setup_loaded {R w} (a : ReplyRun l R s i idx pt keys sig code t w)
    (_o : ReplyAccess l R s i idx pt keys sig code t) (h : TextLoans W l s i) (text : Retains W s t) :
    Loaded W s (w.setupVisits l t) ∧ Retains W s w.rest.rest.rest.drawn := by
  obtain ⟨one,start⟩ := a.copied.loaded h text
  have path := a.rest.path
  have installed := path.text h start
  obtain ⟨two,iv⟩ := path.result.loaded h installed
  obtain ⟨three,tail⟩ := a.rest.rest.path.loaded h iv
  obtain ⟨four,done⟩ := a.rest.rest.rest.path.loaded h tail
  exact ⟨((one.append two).append three).append four,done⟩

end Discv5.OnWhoareyou.X86_64
