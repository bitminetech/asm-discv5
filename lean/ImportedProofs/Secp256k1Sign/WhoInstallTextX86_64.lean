import ImportedProofs.Secp256k1Sign.WhoAuthTextX86_64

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

open SessionPut.ExpectedX86_64 (outputSlot)
open Crypto.X86_64 (byteView_write64)
open Crypto.ARM64.Imported (read8_of_cell)

theorem Retains.afterArgs {e : Edge} (o : TextLoans W l s i)
    (pc : t.rip = s.rip + BitVec.ofNat 64 (offset (.args e))) (text : Retains W s t)
    (ip : (execute (block l (.args e)) t).rip = s.rip + BitVec.ofNat 64 (site e))
    (live : (execute (block l (.args e)) t).ms = none)
    (sp : (execute (block l (.args e)) t).regs.get .rsp = s.regs.rsp - 56)
    (after : Retains W s (execute (block l (.args e)) t)) :
    Loaded W s (callVisits l e t) ∧ Retains W s (invokeSite l e t) := by
  refine ⟨enter_loaded pc text ip after,?_⟩
  have call : execute (block l (.call e)) (execute (block l (.args e)) t) =
      enter l e s.rip (execute (block l (.args e)) t) := call_effect l e _ _ live ip (o.targets e)
  apply after.push (back := s.rip + BitVec.ofNat 64 (site e + 5)) o
  have st : (execute (block l (.args e)) t).regs.get .rsp - 8#64 = s.regs.rsp - 64 := by
    rw [sp,BitVec.sub_sub];rfl
  rw [invokeSite,call]
  simp only [enter,st]

theorem AtPut.loaded {g tr} (a : AtPut g l s i j pt keys sig t v tr) (h : TextLoans W l s i)
    (text : Retains W s t) :
    Loaded W s (callVisits l .copyPoint t ++ callVisits l .install v) ∧ Retains W s (invokeSite l .install v) := by
  have valid := a.kept.valid
  have room := valid.room
  have dst : Within (outgoingPoint i) i.layout.scratch :=
    offset_within (off := 1360) (n := 33) valid.scratch.1 (by omega) (by decide)
  obtain ⟨first,call⟩ := (plain_copy_point l).loaded a.start.ip
    a.start.signed.active.stack a.start.signed.active.live h text
  have next := call.copy (dst := outgoingPoint i) a.start.entry a.run a.start.call.dst
    (by rw [a.start.call.len];rfl)
    dst.1 (fun q hit seen => (h.separate q hit).held (.inr (dst.2 _ seen)))
  obtain ⟨second,entered⟩ := (plain_install l).loaded a.pc a.next.stack a.next.live h next
  exact ⟨first.append second,entered⟩

theorem InstalledPath.text {D owner g f tr} (a : InstalledPath l D owner g f s i idx pt keys sig t v tr)
    (h : TextLoans W l s i) (text : Retains W s t) : Retains W s v := by
  have start := a.start
  have slot := chosen_inside start.kept.valid
  have frame := (_root_.X86_64.discv5_session_put.equal.memorySafety _ _ _ _ _ _ _ start.entry a.run).1
  apply text.next
  intro q hit
  have free := h.separate q hit
  apply frame
  · exact fun z => free.stack (start.sub.2 _ z)
  · unfold outputSlot
    rw [put_selected start.call.args start.offer.session]
    exact fun z => free.held (.inl (slot.2 _ z))

theorem AfterPut.loaded (a : AfterPut s i j keys u v) (h : TextLoans W l s i)
    (text : Retains W s v) :
    Loaded W s (callVisits l .drawIV v) ∧ Retains W s (invokeSite l .drawIV v) := by
  obtain ⟨pc,live,_,sp,_,_,_,_,_,mem,_⟩ := draw_iv v a.active.live
  have pos : (execute (drawArgs .iv) v).rip = s.rip + 314 := by rw [pc,a.pc,BitVec.add_assoc]; rfl
  refine Retains.afterArgs h a.pc text pos live (sp.trans a.active.stack) ?_
  have eq : byteView (execute (drawArgs .iv) v).mem = flagged i (byteView v.mem) := by
    rw [mem,show v.regs.get .r12 = _ from a.active.header,show v.regs.get .rax = _ from a.selected,
      byteView_write64,byteView_write64]
    rfl
  apply text.next
  intro q hit
  change (byteView (execute (drawArgs .iv) v).mem).read8 q = (byteView v.mem).read8 q
  rw [eq]
  exact read8_of_cell q (flagged_frame a.kept.valid _ q (h.separate q hit).held)

end Discv5.OnWhoareyou.X86_64
