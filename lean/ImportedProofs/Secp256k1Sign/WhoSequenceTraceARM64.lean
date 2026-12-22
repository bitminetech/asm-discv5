import ImportedProofs.Secp256k1Sign.WhoDecisionARM64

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

theorem descriptor_events (s : State) (g : CompareAccess s) :
    decodedEvents attachArgs s = linear s.pc s.sp [[],
      [⟨true,s.readReg64 .x21 + 216,8⟩],[],[⟨true,s.readReg64 .x21 + 200 + 0,8⟩],[],
      [⟨true,s.readReg64 .x21 + 208,8⟩],[⟨false,s.readReg64 (.gpr 28) + 224,8⟩],
      [⟨false,s.readReg64 .x20 + 104,8⟩]] := by
  rw [attachArgs,
    event_cons,address_effect,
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
    event_cons,read_word _ 9 28 224 (by decide) (by
      simpa (config := {decide := true}) [State.advancePC,State.readReg64,State.writeReg64,
        State.setMem,RegFile.read,RegFile.write,BitVec.add_assoc] using g.access3),event_cons,read_word _ 10 20 104 (by decide) (by
      simpa (config := {decide := true}) [State.advancePC,State.readReg64,State.writeReg64,
        State.setMem,RegFile.read,RegFile.write,BitVec.add_assoc] using g.access4)]
  rw [show s.readReg64 .x21 + 216 = (s.readReg64 .x21 + 200) + 16 by rw [BitVec.add_assoc];rfl,
    show s.readReg64 .x21 + 208 = (s.readReg64 .x21 + 200) + 8 by rw [BitVec.add_assoc];rfl]
  rfl

theorem sequence_events (s : State) :
    decodedEvents sequenceTest s =
      [observation s.pc (s.pc + 4) s.sp s.sp,
       observation (s.pc + 4) (runDecoded sequenceTest s).pc s.sp (runDecoded sequenceTest s).sp] := rfl

theorem AtSequence.events (l : LinkLayout) (a : AtSequence s i j pt keys sig t)
    (b : AtSequence u k j qt keys' sig' z) (pc : s.pc = u.pc) (sp : s.sp = u.sp)
    (pub : SearchPublic i k) (age : older i = older k) (g : CompareAccess t) (f : CompareAccess z) :
    decodedEvents (block l (.test .attach)) t = decodedEvents (block l (.test .attach)) z := by
  have left := a.decide_record g
  have right := b.decide_record f
  have next := left.pc
  rw [pc,age,← right.pc] at next
  have top := left.active.stack.trans ((congrArg (· - 96) sp).trans right.active.stack.symm)
  unfold checkRecord at next top
  have x := prepare_attach t g.access0 g.access1 g.access2 g.access3 g.access4
  have y := prepare_attach z f.access0 f.access1 f.access2 f.access3 f.access4
  have hdr : i.layout.header.base = k.layout.header.base := congrArg (· + 1200) pub.context
  rw [show block l (.test .attach) = attachArgs ++ sequenceTest from rfl,
    decodedEvents_append,decodedEvents_append,descriptor_events t g,descriptor_events z f,
    sequence_events,sequence_events,next,top,x.1,y.1,x.2.2.2.1,y.2.2.2.1,
    a.pc,b.pc,a.active.stack,b.active.stack,a.active.header,b.active.header,
    a.active.state,b.active.state,a.active.work,b.active.work,hdr,pc,sp,pub.state,pub.context]

end Discv5.OnWhoareyou.ARM64
