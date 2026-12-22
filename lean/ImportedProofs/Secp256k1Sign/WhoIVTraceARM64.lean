import ImportedProofs.Secp256k1Sign.WhoFlagKeepARM64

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


variable {keys keys' : EthLibIdentity.Networking.Discv5.SessionKeys} {j : Nat}
open private store_word from ImportedProofs.Secp256k1Sign.WhoDrawARM64

theorem iv_arg_events (l : LinkLayout) (s : State)
    (first : s.mem.canWrite (s.readReg64 .x0 + 104) 8 = true)
    (second : (s.mem.write64 (s.readReg64 .x0 + 104) 1).canWrite (s.readReg64 .x21 + 32) 8 = true) :
    decodedEvents (block l (.args .drawIV)) s =
      linear s.pc s.sp [[],[],[⟨true,s.readReg64 .x0 + 104,8⟩],[],
        [⟨true,s.readReg64 .x21 + 32,8⟩],[],[],[]] := by
  change decodedEvents (drawArgs .iv) s = _
  rw [drawArgs,event_cons,move_effect,event_cons,imm,event_cons,store_word _ 22 104 (by exact first),
    event_cons,imm,event_cons,store_word _ 21 32 (by exact second),event_cons,move_effect,
    event_cons,address_effect,event_cons,imm]
  rfl

theorem AfterPut.iv_events {v w : State} (l : LinkLayout) (a : AfterPut s i j keys v t)
    (b : AfterPut u k j keys' w z) (pc : s.pc = u.pc) (sp : s.sp = u.sp) (pub : CachePublic i k)
    (one : t.mem.canWrite ((chosenSlot i).base + 104) 8 = true)
    (two : (withCounter i t.mem).canWrite (i.layout.header.base + 32) 8 = true)
    (one' : z.mem.canWrite ((chosenSlot k).base + 104) 8 = true)
    (two' : (withCounter k z.mem).canWrite (k.layout.header.base + 32) 8 = true) :
    invokeEvents l .drawIV t = invokeEvents l .drawIV z := by
  unfold withCounter at two two'
  rw [← a.selected] at one two
  rw [← a.active.header] at two
  rw [← b.selected] at one' two'
  rw [← b.active.header] at two'
  have x := draw_iv t one two
  have y := draw_iv z one' two'
  have ip : (runDecoded (drawArgs .iv) t).pc = s.pc + 308 := by rw [x.1,a.pc,BitVec.add_assoc];rfl
  have jp : (runDecoded (drawArgs .iv) z).pc = u.pc + 308 := by rw [y.1,b.pc,BitVec.add_assoc];rfl
  have header : i.layout.header.base = k.layout.header.base := congrArg (· + 1200) pub.work
  rw [invokeEvents,invokeEvents,iv_arg_events _ _ one two,iv_arg_events _ _ one' two',
    show block l (.args .drawIV) = drawArgs .iv from rfl,call_events _ _ s.pc _ ip,
    call_events _ _ u.pc _ jp,ip,jp,x.2.2.1,y.2.2.1,a.pc,b.pc,a.active.stack,b.active.stack,
    a.selected,b.selected,a.active.header,b.active.header,header,pub.chosen,pc,sp]

end Discv5.OnWhoareyou.ARM64
