import ImportedProofs.Secp256k1Sign.WhoNonceKeepARM64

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

open private imm add_offset from ImportedProofs.Secp256k1Sign.WhoDrawARM64
open Discv5.RecordBuild.ARM64 (read_word)
open Discv5.RecordChange.ARM64 (linear)

variable {j : Nat}
open private put_marker marker_value put_word from ImportedProofs.Secp256k1Sign.WhoPacketARM64

structure StampAccess (s : State) : Prop where
  access0 : s.mem.canWrite (s.readReg64 .x19 + 124) 1 = true
  access1 : (s.mem.write8 (s.readReg64 .x19 + 124) 2).canRead (s.readReg64 (.gpr 28) + 24) 8 = true
  access2 : (s.mem.write8 (s.readReg64 .x19 + 124) 2).canWrite (s.readReg64 .x19 + 128) 8 = true

theorem resend_events (s : State) (g : StampAccess s) :
    decodedEvents resendArgs s = linear s.pc s.sp
      [[],[⟨true,s.readReg64 .x19 + 124,1⟩],[⟨false,s.readReg64 (.gpr 28) + 24,8⟩],
       [],[⟨true,s.readReg64 .x19 + 128,8⟩],[],[]] := by
  rw [resendArgs,event_cons,marker_value,
    event_cons,put_marker _ (by exact g.access0),
    event_cons,read_word _ 9 28 24 (by decide) (by exact g.access1),
    event_cons,address_effect,
    event_cons,put_word _ (.gpr 9) 19 128 (by exact g.access2),
    event_cons,move_effect,event_cons,move_effect]
  rfl

theorem Sending.stamp_events (x : Sending s i j t) (y : Sending u k j z)
    (pc : s.pc = u.pc) (sp : s.sp = u.sp) (pub : SearchPublic i k)
    (pos : t.pc = s.pc + 524) (pos' : z.pc = u.pc + 524)
    (a : StampAccess t) (b : StampAccess z) (l : LinkLayout) :
    invokeEvents l .resend t = invokeEvents l .resend z := by
  have dst : request i j = request k j := by
    unfold request RequestDispatch.record SendMessage.Layout.atOffset SendMessage.Layout.stateArea
    rw [pub.state]
  obtain ⟨ip,_,_,stack,_⟩ := prepare_resend t a.access0 a.access1 a.access2
  obtain ⟨jp,_,_,top,_⟩ := prepare_resend z b.access0 b.access1 b.access2
  have first : (runDecoded resendArgs t).pc = s.pc + 552 := by rw [ip,pos,BitVec.add_assoc];rfl
  have second : (runDecoded resendArgs z).pc = u.pc + 552 := by rw [jp,pos',BitVec.add_assoc];rfl
  rw [invokeEvents,invokeEvents,resend_decoded,resend_events _ a,resend_events _ b,
    call_events _ _ s.pc _ first,call_events _ _ u.pc _ second,ip,jp,stack,top,
    pos,pos',x.stack,y.stack,x.work,y.work,x.slot,y.slot,dst,pub.context,pc,sp]

end Discv5.OnWhoareyou.ARM64
