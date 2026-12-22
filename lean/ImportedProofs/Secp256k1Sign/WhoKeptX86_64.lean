import ImportedProofs.Secp256k1Sign.WhoSimpleX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.X86_64 (Event byteView)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (callerEnter enteredCaller entered_caller_state caller_enter_execution move move_effect)
open Crypto.P256.PointLoad.X86_64 (parentTrace Image)
open Crypto.Kzg.FrFromBytes.X86_64 (wrapperShape)
open Discv5.IDSign.X86_64 (parent_events)
open Discv5.RecordChange.X86_64 (stack_view leave_view)
open Discv5.RecordBuild.X86_64 (parent_append)
open Discv5.IDVerify.X86_64.CallerABI (returnPC Returned)
open Discv5.RequestFind.X86_64 (Authority)

set_option maxRecDepth 52000
set_option maxHeartbeats 3600000

variable {l : LinkLayout} {a b : Authority} {s t u z : Cpu} {i k : Input}
    {xs : List RequestFind.X86_64.Access}

open Discv5.Copy.X86_64 (Entry Completed Grants)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X86_64 (byteView_read)
open Crypto.HMACSHA256.X86_64 (savedBase)
open Discv5.RecordBuild.X86_64 (Saved)

variable {v : Cpu} {j : Nat} {e : Edge} {d : Party} {pt : Vector UInt8 33}

structure Intact (s : Cpu) (i : Input) (v : Cpu) : Prop where
  valid : i.layout.Valid i.send
  free : ∀ b < 56, ¬held i (savedBase s + BitVec.ofNat 64 b)
  actions : ∀ p, i.layout.actions.Contains p → ∀ b < 8, p ≠ s.regs.rsp - 64 + BitVec.ofNat 64 b
  queue : PacketEncode.SameBytes i.mem (byteView v.mem) i.layout.actions
  saved : Saved s v

theorem Accepted.intact {scope auth} (a : Accepted l s i j pt v) (o : SavedAccess s i scope auth) :
    Intact s i v := ⟨a.valid,o.outside,a.actions,a.queue,a.saved⟩

theorem PlainArgs.events (op : PlainArgs l e) (pc : s.rip = u.rip) (sp : s.regs.rsp = u.regs.rsp)
    (ip : t.rip = s.rip + BitVec.ofNat 64 (offset (.args e)))
    (jp : z.rip = u.rip + BitVec.ofNat 64 (offset (.args e)))
    (top : t.regs.rsp = s.regs.rsp - 56) (top' : z.regs.rsp = u.regs.rsp - 56)
    (live : t.ms = none) (live' : z.ms = none) :
    invokeEvents l e t = invokeEvents l e z := by
  obtain ⟨a,b,_,_,c⟩ := op t _ live ip
  obtain ⟨d,f,_,_,g⟩ := op z _ live' jp
  have x : (execute (block l (.args e)) t).regs.rsp = t.regs.rsp := b
  have y : (execute (block l (.args e)) z).regs.rsp = z.regs.rsp := f
  rw [invokeEvents,invokeEvents,c,g,call_events,call_events,a,d,x,y,top,top',ip,jp,pc,sp]

theorem Intact.push {back : Val} (h : Intact s i u)
    (mem : v.mem = u.mem.writeSize .q (s.regs.rsp - 64) back) : Intact s i v := by
  refine ⟨h.valid,h.free,h.actions,h.queue.trans ⟨h.valid.actions.1,?_⟩,?_⟩
  · intro q hit
    rw [mem,byteView_read,byteView_read,Mem.writeSize,Discv5.Bucket.X86_64.writeN_outside]
    exact h.actions q hit
  · intro b hb
    rw [mem,saved_push _ _ _ _ hb]
    exact h.saved b hb

theorem Intact.invoke (h : Intact s i v) (op : PlainArgs l e)
    (pc : v.rip = s.rip + BitVec.ofNat 64 (offset (.args e)))
    (top : v.regs.rsp = s.regs.rsp - 56) (live : v.ms = none)
    (address : canonical (target l s.rip e) = true) : Intact s i (invokeSite l e v) := by
  obtain ⟨ip,sp,mem,ok,_⟩ := op v _ live pc
  apply h.push (back := s.rip + BitVec.ofNat 64 (site e + 5))
  unfold invokeSite
  have call : execute (block l (.call e)) (execute (block l (.args e)) v) =
      enter l e s.rip (execute (block l (.args e)) v) := call_effect l e _ _ ok ip address
  rw [call,enter]
  have stack : v.regs.get .rsp - 8#64 = s.regs.rsp - 64 := by
    rw [show v.regs.get .rsp = _ from top,BitVec.sub_sub]
    rfl
  dsimp only
  rw [mem,sp,stack]

theorem Intact.party {g tr} (h : Intact s i u) (w : waiting i = some j)
    (site : PartyCall l s i j d u) (entry : Entry g u) (run : Completed u v tr) :
    Intact s i v := by
  have room := loan h.valid w
  refine ⟨h.valid,h.free,h.actions,h.queue.trans (site.actions h.valid room entry run),?_⟩
  have moved := copy_effect entry run (n := 32) (by rw [site.len]; rfl)
  rw [site.dst,← Party.width i d] at moved
  intro b hb
  apply Eq.trans _ (h.saved b hb)
  apply moved.frame
  intro k hk eq
  change savedBase s + BitVec.ofNat 64 b = (d.dst i).base + BitVec.ofNat 64 k at eq
  have dst := (Party.room room d).1
  apply h.free b hb
  rw [eq]
  exact .inr (dst.2 _ (caller_region_contains_offset _ dst.1 k hk))

theorem Parties.intact {g x y first second} (h : Parties g l s i j pt v x y first second)
    (start : IdentityStart g l s i j pt v) (kept : Intact s i v) :
    Intact s i (invokeSite l .derive y) := by
  have a := (kept.invoke (plain_copy_local l) start.pc start.active.stack start.active.live
    start.localIP).party start.matched h.first.call h.first.entry h.first.ran
  have b := (a.invoke (plain_copy_remote l) h.first.pc h.first.next.stack h.first.next.live
    start.remoteIP).party start.matched h.call h.entry h.ran
  exact b.invoke (plain_derive l) h.pc h.next.stack h.next.live start.deriveIP

end Discv5.OnWhoareyou.X86_64
