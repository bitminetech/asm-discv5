import ImportedProofs.Secp256k1Sign.WhoSimpleARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append frameEnterEvents frameReturnEvents
  save_code_events saveCode enteredState enter_code)
open Crypto.X25519.Mul.ARM64 (mov)
open Crypto.P256.ModPow.ARM64 (address)
open Discv5.Imported.Secp256k1LiftX.ARM64 (SaveAccess)
open Discv5.Baseline (Address)
open Discv5.RecordBuild.ARM64 (observation Returned)
open Discv5.RecordChange.ARM64 (event_cons leave_events)
open Discv5.IDVerify.ARM64 (move_effect address_effect run_cons)

set_option maxRecDepth 46000
set_option maxHeartbeats 3500000

variable {l : LinkLayout} {s t u z : State} {i k : Input}
    {xs : List RequestFind.ARM64.Access}

open Discv5.Copy.ARM64 (Entry Completed)
open Crypto.ARM64.Imported (caller_region_contains_offset)

variable {v : State} {j : Nat} {e : Edge} {d : Party} {pt : Vector UInt8 33}

structure Intact (s : State) (i : Input) (v : State) : Prop where
  valid : i.layout.Valid i.send
  free : ∀ b < 96, ¬held i (s.sp - 96 + BitVec.ofNat 64 b)
  queue : PacketEncode.SameBytes i.mem v.mem i.layout.actions
  saved : SavedCells s v

theorem Accepted.intact (a : Accepted l s i j pt v) (o : Opening l s i) : Intact s i v :=
  ⟨a.valid,o.free,a.queue,a.saved⟩

theorem PlainArgs.events (op : PlainArgs l e) (pc : s.pc = u.pc) (sp : s.sp = u.sp)
    (ip : t.pc = s.pc + BitVec.ofNat 64 (offset (.args e)))
    (jp : z.pc = u.pc + BitVec.ofNat 64 (offset (.args e)))
    (top : t.sp = s.sp - 96) (top' : z.sp = u.sp - 96) :
    invokeEvents l e t = invokeEvents l e z := by
  obtain ⟨a,b,_,c⟩ := op t _ ip
  obtain ⟨d,f,_,g⟩ := op z _ jp
  rw [invokeEvents,invokeEvents,c,g,call_events _ _ _ _ a,call_events _ _ _ _ d,
    a,d,b,f,top,top',ip,jp,pc,sp]

theorem Intact.invoke (h : Intact s i v) (op : PlainArgs l e)
    (pc : v.pc = s.pc + BitVec.ofNat 64 (offset (.args e))) :
    Intact s i (invokeSite l e v) := by
  have a := op v _ pc
  have mem : (invokeSite l e v).mem = v.mem := by
    unfold invokeSite
    rw [show block l (.call e) = [branch l e] from rfl,call_effect _ _ _ _ a.1]
    exact a.2.2.1
  refine ⟨h.valid,h.free,?_,?_⟩
  · rw [mem]; exact h.queue
  · unfold SavedCells
    rw [mem]; exact h.saved

theorem Intact.party {tr} (h : Intact s i u) (w : waiting i = some j)
    (site : PartyCall l s i j d u) (g : Entry u) (run : Completed u v tr) :
    Intact s i v := by
  have room := loan h.valid w
  refine ⟨h.valid,h.free,h.queue.trans (site.actions h.valid room g run),?_⟩
  have safe := _root_.ARM64.discv5_copy.equal.memorySafety u v tr g run
  intro b hb
  apply Eq.trans _ (h.saved b hb)
  apply safe.2.1
  rintro ⟨k,hk,eq⟩
  rw [site.len,← Party.width i d] at hk
  rw [site.dst] at eq
  have dst := (Party.room room d).1
  apply h.free b hb
  rw [eq]
  exact .inr (dst.2 _ (caller_region_contains_offset _ dst.1 k hk))

theorem Parties.intact {x y first second} (h : Parties l s i j pt v x y first second)
    (start : IdentityStart l s i j pt v) (kept : Intact s i v) :
    Intact s i (invokeSite l .derive y) := by
  have a := (kept.invoke (plain_copy_local l) start.pc).party start.matched
    h.first.call h.first.entry h.first.ran
  have b := (a.invoke (plain_copy_remote l) h.first.pc).party start.matched h.call h.entry h.ran
  exact b.invoke (plain_derive l) h.pc

end Discv5.OnWhoareyou.ARM64
