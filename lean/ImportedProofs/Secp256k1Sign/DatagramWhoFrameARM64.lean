import ImportedProofs.Secp256k1Sign.DatagramWhoCallARM64
import ImportedProofs.Secp256k1Sign.DatagramCallerFrameARM64

namespace Discv5.OnWhoareyou.ARM64
open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open OnDatagram.ARM64 (ParentByte ParentFrame Entered Tail)
open Discv5.IDVerify.ARM64 (run_cons)

set_option maxRecDepth 50000
set_option maxHeartbeats 4200000

variable {s t : State} {l : LinkLayout} {i : Input} {p : Parameters} {a : Invocation p} {z : Journey}

theorem Journey.exit_visit (z : Journey) (l : LinkLayout) (s : State) (i : Input) :
    (.exit,z.returnSite l i) ∈ z.visits l s i := by
  cases z with
  | idle => simp [Journey.returnSite,Journey.visits]
  | answer j w out =>
    rcases out with _ | ⟨pt,x,_ | ⟨keys,y,_ | ⟨sig,v⟩⟩⟩ <;>
      simp [Journey.returnSite,Journey.visits,ReplyStates.visits,SequenceStates.visits,WireStates.visits]

theorem load_pair_mem (r k : Reg) (mode : AddrMode) (t : State) :
    (runDecoded [.ldp .W64 false r k mode] t).mem = t.mem := by
  change (execLdp .W64 false r k mode t).mem = _
  simp only [execLdp]
  repeat' first | rfl | contradiction | split

theorem leave_mem (l : LinkLayout) (t : State) : (leaveSite l t).mem = t.mem := by
  rw [leaveSite,exit_decoded,RecordChange.ARM64.leave,Crypto.HMACSHA256.ARM64.restoreCode,
    run_cons,run_cons,run_cons,run_cons,run_cons,run_cons]
  have ret (v : State) : (runDecoded [.ret .lr] v).mem = v.mem := rfl
  simp only [ret,load_pair_mem]

theorem DatagramCall.keep {W : Address → Prop} (h : DatagramCall a z)
    (borrow : CallerAccess W p.link a.cpu a.input p.code)
    (signing : ∀ q, W q → p.plan.auth.caller q) :
    ReadableFrame W a.cpu (z.out p.link a.input) := by
  have frame := (Performed.located h.run a.resources borrow
    (fun q hit => Or.inr (signing q hit)) _ (z.exit_visit _ _ _)).2
  exact frame.via (leave_mem _ _)

theorem DatagramCall.tail {addr : OnDatagram.ARM64.LinkLayout} {buf : OnDatagram.Buffers}
    {packet : OnDatagram.Input} {msg : OnDatagram.Delivery} (h : DatagramCall a z)
    (site : Entered addr s.pc (s.sp-96) buf packet msg a.cpu)
    (frame : ParentFrame addr s a.cpu)
    (borrow : CallerAccess (ParentByte addr s) p.link a.cpu a.input p.code)
    (signing : ∀ q, ParentByte addr s q → p.plan.auth.caller q)
    (perm : OnDatagram.ARM64.ExitAccess addr s (z.out p.link a.input)) :
    Tail addr s msg.destination (z.out p.link a.input) :=
  frame.tail (h.returned.pc.trans site.back) h.returned.live
    (h.returned.stack.trans site.stack) perm (h.keep borrow signing).byte

end Discv5.OnWhoareyou.ARM64
