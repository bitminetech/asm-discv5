import ImportedProofs.Secp256k1Sign.DatagramWhoCallX86_64
import ImportedProofs.Secp256k1Sign.DatagramCallerFrameX86_64

namespace Discv5.OnWhoareyou.X86_64
open X86
open Discv5.Baseline (Address)
open OnDatagram.X86_64 (ParentByte ParentFrame Entered Tail)
open Crypto.Baseline (Authority)

set_option maxRecDepth 50000
set_option maxHeartbeats 4200000

variable {s t : Cpu} {l : LinkLayout} {i : Input} {p : Parameters} {a : Invocation p} {z : Journey}

theorem Journey.exit_visit (z : Journey) (l : LinkLayout) (s : Cpu) (i : Input) :
    (.exit,z.returnSite l i) ∈ z.visits l s i := by
  cases z with
  | idle => simp [Journey.returnSite,Journey.visits]
  | answer j w out =>
    rcases out with _ | ⟨pt,x,_ | ⟨keys,y,_ | ⟨sig,v⟩⟩⟩ <;>
      simp [Journey.returnSite,Journey.visits,ReplyStates.visits,SequenceStates.visits,WireStates.visits]

theorem DatagramCall.keep {W : Address → Prop} (h : DatagramCall a z)
    (borrow : CallerAccess W p.link a.cpu a.input p.code)
    (owner : ∀ q, W q → a.owner.scope.protected q ∧ ¬a.owner.key.writable q)
    (signing : ∀ q, W q → p.plan.auth.caller q) :
    Retains W a.cpu (z.out p.link a.input) := by
  have frame := (Performed.loaded h.run a.resources borrow owner
    (fun q hit => Or.inr (signing q hit)) _ (z.exit_visit _ _ _)).2
  exact frame.via h.returned.memory

theorem DatagramCall.tail {addr : OnDatagram.X86_64.LinkLayout} {buf : OnDatagram.Buffers}
    {packet : OnDatagram.Input} {msg : OnDatagram.Delivery} {A : Authority} (h : DatagramCall a z)
    (site : Entered addr s.rip (s.regs.rsp-56) buf packet msg a.cpu)
    (frame : ParentFrame A addr s a.cpu)
    (borrow : CallerAccess (ParentByte addr s) p.link a.cpu a.input p.code)
    (owner : ∀ q, ParentByte addr s q → a.owner.scope.protected q ∧ ¬a.owner.key.writable q)
    (signing : ∀ q, ParentByte addr s q → p.plan.auth.caller q)
    (perm : OnDatagram.X86_64.ExitAccess A addr s msg.destination (z.out p.link a.input)) :
    Tail A addr s msg.destination (z.out p.link a.input) := by
  have stack : (z.out p.link a.input).regs.rsp = a.cpu.regs.rsp + 8 := h.returned.stack
  rw [site.stack,BitVec.sub_add_cancel] at stack
  exact frame.tail (h.returned.pc.trans site.back) h.returned.live stack perm
    (h.keep borrow owner signing)

end Discv5.OnWhoareyou.X86_64
