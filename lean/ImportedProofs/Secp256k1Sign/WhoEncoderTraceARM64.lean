import ImportedProofs.Secp256k1Sign.WhoAtEncoderARM64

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


open private put_word from ImportedProofs.Secp256k1Sign.WhoPacketARM64
variable {pt qt : Vector UInt8 33} {sig sig' : ByteArray}

theorem encoder_events (s : State) (g : EncodeAccess s) :
    decodedEvents encodeArgs s = linear s.pc s.sp
      [[],[],[⟨true,s.readReg64 (.gpr 28) + 6776 + 16,8⟩],[],
       [⟨true,s.readReg64 (.gpr 28) + 6776 + 0,8⟩],[],
       [⟨true,s.readReg64 (.gpr 28) + 6776 + 8,8⟩],[],[],[],[],[],[],[]] := by
  rw [encodeArgs,
    event_cons,imm,
    event_cons,add_offset,
    event_cons,put_word _ .xzr 9 16 (by
      simpa (config := {decide := true}) [State.advancePC,State.readReg64,State.writeReg64,
        State.setMem,RegFile.read,RegFile.write,BitVec.add_assoc] using g.access0),
    event_cons,imm,
    event_cons,put_word _ (.gpr 17) 9 0 (by
      simpa (config := {decide := true}) [State.advancePC,State.readReg64,State.writeReg64,
        State.setMem,RegFile.read,RegFile.write,BitVec.add_assoc] using g.access1),
    event_cons,imm,
    event_cons,put_word _ (.gpr 17) 9 8 (by
      simpa (config := {decide := true}) [State.advancePC,State.readReg64,State.writeReg64,
        State.setMem,RegFile.read,RegFile.write,BitVec.add_assoc] using g.access2),
    event_cons,move_effect,
    event_cons,move_effect,
    event_cons,address_effect,
    event_cons,imm,
    event_cons,add_offset,
    event_cons,imm,event_cons,add_offset]
  rfl

theorem AfterMessage.events {v w : State} {tr : List RequestMessage.ARM64.Access}
    (x : AfterMessage l s i j pt keys sig v t tr)
    (y : AfterMessage l u k j qt keys' sig' w z tr)
    (pc : s.pc = u.pc) (sp : s.sp = u.sp) (pub : SearchPublic i k)
    (a : EncodeAccess t) (b : EncodeAccess z) :
    invokeEvents l .encode t = invokeEvents l .encode z := by
  obtain ⟨ip,_,_,stack,_⟩ := prepare_encode t a.access0 a.access1 a.access2
  obtain ⟨jp,_,_,top,_⟩ := prepare_encode z b.access0 b.access1 b.access2
  have first : (runDecoded encodeArgs t).pc = s.pc + 488 := by rw [ip,x.pc,BitVec.add_assoc];rfl
  have second : (runDecoded encodeArgs z).pc = u.pc + 488 := by rw [jp,y.pc,BitVec.add_assoc];rfl
  rw [invokeEvents,invokeEvents,encode_decoded,encoder_events _ a,encoder_events _ b,
    call_events _ _ s.pc _ first,call_events _ _ u.pc _ second,ip,jp,stack,top,
    x.pc,y.pc,x.active.stack,y.active.stack,x.active.work,y.active.work,pub.context,pc,sp]

end Discv5.OnWhoareyou.ARM64
