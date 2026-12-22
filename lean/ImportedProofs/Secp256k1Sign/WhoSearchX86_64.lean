import ImportedProofs.Secp256k1Sign.WhoTraceX86_64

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

def prefixEvents (l : LinkLayout) (i : Input) (s t : Cpu) :=
  [parentTrace (block l (.args .findRequest)) s,
   parentTrace (block l (.call .findRequest)) (execute prepare s),
   parentTrace (block l (.test .found)) t] ++
    if (find i).isSome then
      [parentTrace (block l (.test .pending)) (execute (block l (.test .found)) t)]
    else []

theorem Arrived.same (x : Arrived a l s i t xs) (y : Arrived b l u k z xs)
    (left : Opening a l s i) (right : Opening b l u k)
    (pc : s.rip = u.rip) (sp : s.regs.rsp = u.regs.rsp) (pub : SearchPublic i k) :
    prefixEvents l i s t = prefixEvents l k u z := by
  have ls := left.start.live
  have lu := right.start.live
  have one := open_frame s ls
  have two := open_frame u lu
  have slots : (execute prepare s).regs.rsp = (execute prepare u).regs.rsp :=
    one.stack.trans ((congrArg (· - 56) sp).trans two.stack.symm)
  have lt : t.ms = none := x.run.abi.2.2.2.2.2.2.2.2.1.trans x.run.loan.entry.running
  have lz : z.ms = none := y.run.abi.2.2.2.2.2.2.2.2.1.trans y.run.loan.entry.running
  have ip : t.rip = z.rip := (x.run.abi.1.trans x.run.loan.back).trans
    ((congrArg (· + 29) pc).trans (y.run.abi.1.trans y.run.loan.back).symm)
  obtain ⟨p,f,r,_⟩ := x.run.test l s.rip left.exitOK
  obtain ⟨q,g,h,_⟩ := y.run.test l u.rip right.exitOK
  rw [prefixEvents,prefixEvents,prepare_same l pc sp ls lu,call_events,call_events,one.pc,two.pc,
    slots,found_events _ _ lt,found_events _ _ lz,ip,pending_events _ _ f,pending_events _ _ g,
    p,q,r,h,x.run.result,y.run.result,pub.pointer_eq,pub.hit,pc]

def idleEvents (l : LinkLayout) (i : Input) (s t : Cpu) :=
  prefixEvents l i s t ++ [parentTrace (block l .exit) (dispatch l i t)]

def earlyResult (l : LinkLayout) (i : Input) (t : Cpu) :=
  execute (block l .exit) (dispatch l i t)

structure Ignored (a : Authority) (l : LinkLayout) (s : Cpu) (i : Input) (t : Cpu)
    (xs : List RequestFind.X86_64.Access) : Prop where
  before : Arrived a l s i t xs
  skip : waiting i = none
  position : (dispatch l i t).rip = s.rip + 593
  returned : Returned s (dispatch l i t) (earlyResult l i t)
  correct : ∀ code, Correct i code (byteView (earlyResult l i t).mem)

theorem Arrived.ignore (x : Arrived a l s i t xs) (left : Opening a l s i)
    (skip : waiting i = none) (target : canonical (returnPC s) = true) : Ignored a l s i t xs := by
  have ok := fun code => x.gate.idle (l := l) (code := code) skip left.valid x.kept left.start.live target
  exact ⟨x,skip,(ok (fun _ => False)).1,(ok (fun _ => False)).2.2.1,fun code => (ok code).2.1⟩

theorem Opening.ignored_pair (left : Opening a l s i) (right : Opening b l u k)
    (pc : s.rip = u.rip) (sp : s.regs.rsp = u.regs.rsp) (pub : SearchPublic i k)
    (skip : waiting i = none) (ret : canonical (returnPC s) = true)
    (ret' : canonical (returnPC u) = true) :
    ∃ t z xs, Ignored a l s i t xs ∧ Ignored b l u k z xs ∧
      xs.length ≤ 4053 ∧ idleEvents l i s t = idleEvents l k u z := by
  obtain ⟨t,z,xs,x,y,limit,next⟩ := left.pair right pc sp pub
  refine ⟨t,z,xs,x.ignore left skip ret,y.ignore right (pub.waiting_eq.symm.trans skip) ret',limit,?_⟩
  rw [idleEvents,idleEvents,x.same y left right pc sp pub,exit_decoded,
    leave_view _ x.gate.live,leave_view _ y.gate.live,next,x.gate.sp,y.gate.sp,sp]

end Discv5.OnWhoareyou.X86_64
