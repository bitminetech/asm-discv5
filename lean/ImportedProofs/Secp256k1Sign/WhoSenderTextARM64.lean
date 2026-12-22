import ImportedProofs.Secp256k1Sign.WhoInstallTextARM64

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


open Discv5.SendMessage (Within offset_within)
open Discv5.SendMessage.Layout (atOffset)
open Discv5.StoreBE.ARM64 (output)

theorem SenderPath.loaded {D tr es} (a : SenderPath l D s i idx pt keys sig t u v tr es)
    (h : TextLoans W l s i) (text : Retains W s t) :
    Loaded W s (enter l .copyId u ++ enter l .storeCounter v) ∧ Retains W s (invokeSite l .storeCounter v) := by
  have valid := a.draw.kept.valid
  have room := valid.room
  have dst : Within i.layout.outgoingId i.layout.scratch :=
    offset_within (off := 1240) (n := 32) valid.scratch.1 (by omega) (by decide)
  obtain ⟨first,call⟩ := (plain_copy_id l).loaded a.draw.pc (a.draw.text h text)
  have next := call.copy (dst := i.layout.outgoingId) a.start.entry a.sent.run
    a.start.call.dst a.start.call.len dst.1 (fun q hit seen => (h.separate q hit).held (.inr (dst.2 _ seen)))
  obtain ⟨second,entered⟩ := (plain_store_counter l).loaded a.sent.pc next
  exact ⟨first.append second,entered⟩

theorem SuffixPath.loaded {D step tr} (a : SuffixPath l D s i idx pt keys sig t u v step tr)
    (h : TextLoans W l s i) (text : Retains W s t) :
    Loaded W s (enter l .drawTail u) ∧ Retains W s v := by
  have valid := a.counter.kept.valid
  have room := valid.room
  have dst : Within (atOffset i.layout.scratch 1216 4) i.layout.scratch :=
    offset_within (off := 1216) (n := 4) valid.scratch.1 (by omega) (by decide)
  have stored : Retains W s u := by
    apply text.next
    intro q hit
    apply a.store.frame
    change ¬ (Discv5.Baseline.Region.mk (t.readReg64 .x0) ((output t).size)).Contains q
    rw [a.counter.call.dst,a.store.width]
    exact fun seen => (h.separate q hit).held (.inr (dst.2 _ seen))
  obtain ⟨first,entry⟩ := (plain_draw_tail l).loaded a.tail.pc stored
  exact ⟨first,a.draw.text h entry⟩

def ReplyStates.setupVisits (w : ReplyStates) (l : LinkLayout) (t : State) :=
  (enter l .copyPoint t ++ enter l .install w.copied) ++ enter l .drawIV w.rest.installed ++
    (enter l .copyId w.rest.rest.drawn ++ enter l .storeCounter w.rest.rest.copied) ++
    enter l .drawTail w.rest.rest.rest.stored

theorem ReplyRun.setup_loaded {R w} (a : ReplyRun l R s i idx pt keys sig code t w)
    (o : ReplyAccess l R s i idx pt keys sig code t) (h : TextLoans W l s i) (text : Retains W s t) :
    Loaded W s (w.setupVisits l t) ∧ Retains W s w.rest.rest.rest.drawn := by
  obtain ⟨one,start⟩ := a.copied.loaded h text
  have install := o.next a.copied
  have path := a.rest.path
  have installed := path.text h start
  obtain ⟨two,iv⟩ := path.result.loaded h installed (install.first path) (install.second path)
  obtain ⟨three,tail⟩ := a.rest.rest.path.loaded h iv
  obtain ⟨four,done⟩ := a.rest.rest.rest.path.loaded h tail
  exact ⟨((one.append two).append three).append four,done⟩

end Discv5.OnWhoareyou.ARM64
