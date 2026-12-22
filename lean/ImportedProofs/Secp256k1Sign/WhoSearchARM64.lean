import ImportedProofs.Secp256k1Sign.WhoTraceARM64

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

def prefixEvents (l : LinkLayout) (i : Input) (s t : State) :=
  [decodedEvents (block l (.args .findRequest)) s,
   decodedEvents (block l (.call .findRequest)) (runDecoded prepare s),
   decodedEvents (block l (.test .found)) t] ++
    if (find i).isSome then
      [decodedEvents (block l (.test .pending)) (runDecoded (block l (.test .found)) t)]
    else []

theorem Arrived.same (x : Arrived l s i t xs) (y : Arrived l u k z xs)
    (left : Opening l s i) (right : Opening l u k)
    (pc : s.pc = u.pc) (sp : s.sp = u.sp) (pub : SearchPublic i k) :
    prefixEvents l i s t = prefixEvents l k u z := by
  have one := open_frame s left.start.save
  have two := open_frame u right.start.save
  have ip : t.pc = z.pc := (x.run.abi.1.trans x.run.loan.back).trans
    ((congrArg (· + 40) pc).trans (y.run.abi.1.trans y.run.loan.back).symm)
  have stack : t.sp = z.sp := by
    rw [← x.check.stack,← y.check.stack,x.gate.sp,y.gate.sp,sp]
  have next := x.check.same_pc y.check pc pub
  rw [prefixEvents,prefixEvents,prepare_events _ left.start.save,prepare_events _ right.start.save,
    call_events _ _ s.pc _ one.pc,call_events _ _ u.pc _ two.pc,one.pc,two.pc,one.stack,two.stack,
    found_events,found_events,x.run.test l s.pc,y.run.test l u.pc,ip,pc,sp,stack,pub.pointer_eq,pub.hit]
  have addr (v : State) (p : Address) : (v.setPC p).pc = p := rfl
  have saved (v : State) (p : Address) : (v.setPC p).sp = v.sp := rfl
  simp only [addr,saved,stack]
  cases h : find k with
  | none => rfl
  | some j =>
    have f := pub.hit.trans h
    have first := x.run.readable f
    have second := y.run.readable h
    rw [← x.run.result] at first
    rw [← y.run.result] at second
    have ok : pointer k ≠ 0#64 := pointer_active h right.valid.state.1
    simp only [dispatch,x.run.test l s.pc,y.run.test l u.pc,pc,pub.pointer_eq,ok,
      f,h,Option.isSome,↓reduceIte,pending_decoded] at next
    have step (v : State) (access : v.mem.canRead (v.readReg64 .x0 + 124) 1 = true) :=
      pending_events l (v.setPC (u.pc + 44)) access
    have height (v : State) (access : v.mem.canRead (v.readReg64 .x0 + 124) 1 = true) :=
      (pending_check (v.setPC (u.pc + 44)) u.pc rfl access).2.2.2.1
    simp only [Option.isSome,ok,↓reduceIte]
    rw [step t first,step z second,next,height t first,height z second]
    have arg (v : State) (p : Address) : (v.setPC p).readReg64 .x0 = v.readReg64 .x0 := rfl
    simp only [addr,saved,arg,stack,x.run.result,y.run.result,pub.pointer_eq]

end Discv5.OnWhoareyou.ARM64
