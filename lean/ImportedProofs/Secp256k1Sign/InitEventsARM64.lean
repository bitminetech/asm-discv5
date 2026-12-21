import ImportedProofs.Secp256k1Sign.InitPositionsARM64
import ImportedProofs.Secp256k1Sign.RecordChangeObserveARM64

namespace Discv5.Init.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append frameEnterEvents frameReturnEvents
  save_code_events restore_code_events saveCode enteredState enter_code)
open Crypto.X25519.Mul.ARM64 (mov)
open Crypto.P256.ModPow.ARM64 (address)
open Discv5.Baseline (Address)
open Discv5.RecordBuild.ARM64 (observation read_word)
open Discv5.RecordChange.ARM64 (linear event_cons)
open Discv5.IDVerify.ARM64 (move_effect address_effect run_cons)

set_option maxRecDepth 41000
set_option maxHeartbeats 3500000

private theorem allocate_step (s : State) :
    runDecoded [.addSubImm .W64 .SUB .sp .sp 2160 false] s =
      (s.writeReg64 .sp (s.sp - 2160)).advancePC := by
  simp [runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.writeReg64]
  rw [show (18446744073709549455#64 : BitVec 64) = ~~~2160#64 from rfl, addWithCarry64_sub]

def prologue (pc sp : Address) :=
  frameEnterEvents pc sp 96 ++
    observation (pc+28) (pc+28+4) (sp-96) (sp-96-2160) ::
    linear (pc+28+4) (sp-96-2160) [[],[],[],[],[]]

theorem prepare_events (s : State) (a : Discv5.Imported.Secp256k1LiftX.ARM64.SaveAccess s) :
    decodedEvents prepare s = prologue s.pc s.sp := by
  rw [prepare,decodedEvents_append,save_code_events s 96 a.aligned a.frameAligned a.saved,
    enter_code s 96 a.aligned a.frameAligned a.saved,event_cons,allocate_step]
  rfl

def epilogue (pc sp back : Address) :=
  observation pc (pc+4) sp (sp+2160) ::
    frameReturnEvents (pc+4) (sp+2160) 96 back

theorem leave_events (s : State) (a : ExitAccess s) :
    decodedEvents leave s = epilogue s.pc s.sp (s.mem.read64 (s.sp+2168)) := by
  rw [leave,List.singleton_append,event_cons,pop_effect,
    restore_code_events (popped s) 96 (beq_iff_eq.mpr a.aligned) a.readable]
  have eq : (popped s).mem.read64 ((popped s).sp + 8#64) = s.mem.read64 (s.sp+2168) := by
    change s.mem.read64 (s.sp + 2160#64 + 8#64) = _
    rw [BitVec.add_assoc]; rfl
  rw [eq];rfl

theorem call_events (s : State) (f : Frame) (l : LinkLayout) (e : Edge)
    (h : At f s (site e)) :
    decodedEvents [branch l e] s =
      [observation s.pc (f.target l e) s.sp s.sp] := by
  rw [event_cons,h.branch]
  rfl

theorem keyArgs_events (s : State) :
    decodedEvents keyArgs s = linear s.pc s.sp [[],[]] := rfl

theorem copyArgs_events (s : State) :
    decodedEvents copyArgs s = linear s.pc s.sp [[],[],[]] := rfl

theorem decompressArgs_events (s : State) :
    decodedEvents decompressArgs s = linear s.pc s.sp [[]] := rfl

theorem hashArgs_events (s : State) :
    decodedEvents hashArgs s = linear s.pc s.sp [[],[],[],[]] := rfl

theorem identityArgs_events (s : State) :
    decodedEvents identityArgs s = linear s.pc s.sp [[],[],[],[],[]] := rfl

theorem publicArgs_events (s : State) :
    decodedEvents publicArgs s = linear s.pc s.sp [[],[],[],[],[]] := rfl

theorem endpointArgs_events (s : State) :
    decodedEvents endpointArgs s = linear s.pc s.sp [[],[]] := rfl

theorem buildArgs_events (s : State) :
    decodedEvents buildArgs s = linear s.pc s.sp [[]] := rfl

theorem publishArgs_events (s : State) :
    decodedEvents publishArgs s = linear s.pc s.sp [[],[],[]] := rfl

theorem clearArgs_events (s : State) :
    decodedEvents clearArgs s = linear s.pc s.sp [[],[]] := rfl

theorem ok_events (s : State) :
    decodedEvents ok s = linear s.pc s.sp [[]] := rfl

end Discv5.Init.ARM64
