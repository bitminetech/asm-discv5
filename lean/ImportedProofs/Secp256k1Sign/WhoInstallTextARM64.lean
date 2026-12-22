import ImportedProofs.Secp256k1Sign.WhoKeyTextARM64
import ImportedProofs.Secp256k1Sign.WhoAuthTextARM64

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

theorem Loaded.entered {e : Edge} (ip : t.pc = s.pc + BitVec.ofNat 64 (offset (.args e)))
    (pos : (runDecoded (block l (.args e)) t).pc = s.pc + BitVec.ofNat 64 (site e))
    (text : Retains W s t) (after : Retains W s (invokeSite l e t)) : Loaded W s (enter l e t) := by
  apply enter_loaded ip text pos
  apply after.via
  rw [invokeSite,show block l (.call e) = [branch l e] from rfl,call_effect _ _ _ _ pos]
  rfl

theorem AtPut.loaded {tr} (a : AtPut l s i j pt keys sig t v tr) (h : TextLoans W l s i)
    (text : Retains W s t) :
    Loaded W s (enter l .copyPoint t ++ enter l .install v) ∧ Retains W s (invokeSite l .install v) := by
  have valid := a.kept.valid
  have room := valid.room
  have dst : Within (outgoingPoint i) i.layout.scratch :=
    offset_within (off := 1360) (n := 33) valid.scratch.1 (by omega) (by decide)
  obtain ⟨first,call⟩ := (plain_copy_point l).loaded a.start.ip text
  have next := call.copy (dst := outgoingPoint i) a.start.entry a.run a.start.call.dst a.start.call.len
    dst.1 (fun q hit seen => (h.separate q hit).held (.inr (dst.2 _ seen)))
  obtain ⟨second,entered⟩ := (plain_install l).loaded a.pc next
  exact ⟨first.append second,entered⟩

theorem InstalledPath.text {D tr} (a : InstalledPath l D s i idx pt keys sig t v tr)
    (h : TextLoans W l s i) (text : Retains W s t) : Retains W s v := by
  have start := a.start
  have slot := chosen_inside start.kept.valid
  have frame := (_root_.ARM64.discv5_session_put.equal.memorySafety _ _ _ _ _ start.entry a.run).1
  apply text.next
  intro q hit
  have free := h.separate q hit
  apply frame.2
  · exact fun z => free.stack (start.first.2 _ (DeriveKeys.ARM64.ofWithin _ start.first.1 z))
  · exact fun z => free.stack (start.second.2 _ z)
  · rw [put_selected start.call.args start.offer.session]
    exact fun z => free.held (.inl (slot.2 _ (DeriveKeys.ARM64.ofWithin _ slot.1 z)))

theorem AfterPut.loaded (a : AfterPut s i j keys u v) (h : TextLoans W l s i)
    (text : Retains W s v)
    (one : v.mem.canWrite ((chosenSlot i).base + 104) 8 = true)
    (two : (withCounter i v.mem).canWrite (i.layout.header.base + 32) 8 = true) :
    Loaded W s (enter l .drawIV v) ∧ Retains W s (invokeSite l .drawIV v) := by
  have keep := (a.active.iv a.pc a.selected one two l).2
  have after : Retains W s (invokeSite l .drawIV v) := by
    apply text.next
    intro q hit
    rw [keep]
    exact flagged_frame a.kept.valid _ q (h.separate q hit).held
  unfold withCounter at two
  rw [← a.selected] at one two
  rw [← a.active.header] at two
  have pos : (runDecoded (drawArgs .iv) v).pc = s.pc + 308 := by
    rw [(draw_iv v one two).1,a.pc,BitVec.add_assoc];rfl
  exact ⟨Loaded.entered a.pc pos text after,after⟩

end Discv5.OnWhoareyou.ARM64
