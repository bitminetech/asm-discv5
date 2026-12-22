import ImportedProofs.Secp256k1Sign.WhoMarkARM64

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


open Discv5.Copy.ARM64

structure RecordStart (l : LinkLayout) (s : State) (i : Input) (j : Nat)
    (pt : Vector UInt8 33) (keys : EthLibIdentity.Networking.Discv5.SessionKeys)
    (sig : ByteArray) (t : State) : Prop where
  choice : RecordChoice s i j pt keys sig t
  yes : older i = true
  input : i.Valid
  read : t.mem.canRead (t.readReg64 .x20 + 184) 8 = true
  write : t.mem.canWrite (t.readReg64 .x21 + 216) 8 = true
  entry : Entry (invokeSite l .copyRecord t)



theorem RecordStart.prepare (x : RecordStart l s i j pt keys sig t) :
    RecordCopy l s i j (invokeSite l .copyRecord t) ∧
    ∀ p, held i p → (invokeSite l .copyRecord t).mem.read8 p = (markedRecord i t.mem).read8 p :=
  x.choice.active.copy_record x.choice.kept.valid x.input x.choice.data
    (x.choice.older_pc x.yes) x.read x.write l

theorem RecordStart.advance {v tr} (x : RecordStart l s i j pt keys sig t)
    (run : Completed (invokeSite l .copyRecord t) v tr) :
    AtMessage s i j pt keys sig v := by
  obtain ⟨call,prior⟩ := x.prepare
  obtain ⟨active,ip,data⟩ := call.include_record x.choice.data x.choice.kept.valid x.input x.yes
    prior x.entry run
  have kept := x.choice.mark x.yes x.read x.write l
  exact ⟨kept.record call x.input x.entry run,active,ip,data⟩

theorem record_arg_events (s : State)
    (read : s.mem.canRead (s.readReg64 .x20 + 184) 8 = true)
    (write : s.mem.canWrite (s.readReg64 .x21 + 216) 8 = true) :
    decodedEvents copyRecordArgs s = linear s.pc s.sp
      [[⟨false,s.readReg64 .x20 + 184,8⟩],[⟨true,s.readReg64 .x21 + 216,8⟩],[],[]] := by
  rw [copyRecordArgs,event_cons,read_word _ 2 20 184 (by decide) read,event_cons,
    put_word _ (.gpr 2) 21 216 (by exact write),event_cons,address_effect,event_cons,address_effect]
  rfl

theorem RecordStart.events (x : RecordStart l s i j pt keys sig t)
    (y : RecordStart l u k j qt keys' sig' z)
    (pc : s.pc = u.pc) (sp : s.sp = u.sp) (pub : SearchPublic i k) :
    invokeEvents l .copyRecord t = invokeEvents l .copyRecord z := by
  have hdr : i.layout.header.base = k.layout.header.base := congrArg (· + 1200) pub.context
  obtain ⟨ip,_,_,stack,_⟩ := prepare_copy_record t x.read x.write
  obtain ⟨jp,_,_,top,_⟩ := prepare_copy_record z y.read y.write
  have first : (runDecoded copyRecordArgs t).pc = s.pc + 416 := by
    rw [ip,x.choice.older_pc x.yes,BitVec.add_assoc];rfl
  have second : (runDecoded copyRecordArgs z).pc = u.pc + 416 := by
    rw [jp,y.choice.older_pc y.yes,BitVec.add_assoc];rfl
  rw [invokeEvents,invokeEvents,copy_record_decoded,record_arg_events _ x.read x.write,
    record_arg_events _ y.read y.write,call_events _ _ s.pc _ first,call_events _ _ u.pc _ second,
    ip,jp,stack,top,
    x.choice.older_pc x.yes,y.choice.older_pc y.yes,x.choice.active.stack,y.choice.active.stack,
    x.choice.active.header,y.choice.active.header,x.choice.active.state,y.choice.active.state,
    hdr,pub.state,pc,sp]

end Discv5.OnWhoareyou.ARM64
