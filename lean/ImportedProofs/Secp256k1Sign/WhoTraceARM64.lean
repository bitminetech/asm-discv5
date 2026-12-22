import ImportedProofs.Secp256k1Sign.WhoArrivalARM64
import ImportedProofs.Secp256k1Sign.RecordChangeObserveARM64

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

theorem call_events (l : LinkLayout) (e : Edge) (base : Address) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 (site e)) :
    decodedEvents (block l (.call e)) s =
      [observation s.pc (target l base e) s.sp s.sp] := by
  change decodedEvents [branch l e] s = _
  rw [event_cons,call_effect l e base s pc]
  rfl

theorem prepare_events (l : LinkLayout) (a : SaveAccess s) :
    decodedEvents (block l (.args .findRequest)) s =
      frameEnterEvents s.pc s.sp 96 ++
      [observation (s.pc + 28) (s.pc + 28 + 4) (s.sp - 96) (s.sp - 96),
       observation (s.pc + 28 + 4) (s.pc + 28 + 4 + 4) (s.sp - 96) (s.sp - 96)] := by
  rw [open_decoded,prepare,decodedEvents_append,save_code_events s 96 a.aligned a.frameAligned a.saved,
    enter_code s 96 a.aligned a.frameAligned a.saved,event_cons,move_effect,event_cons,address_effect]
  rfl

theorem found_events (l : LinkLayout) (s : State) :
    decodedEvents (block l (.test .found)) s =
      [observation s.pc (runDecoded (block l (.test .found)) s).pc s.sp
        (runDecoded (block l (.test .found)) s).sp] := rfl

theorem pending_events (l : LinkLayout) (s : State)
    (ok : s.mem.canRead (s.readReg64 .x0 + 124) 1 = true) :
    decodedEvents (block l (.test .pending)) s =
      [observation s.pc (s.pc + 4) s.sp s.sp,
       observation (s.pc + 4) (s.pc + 4 + 4) s.sp s.sp [⟨false,s.readReg64 .x0 + 124,1⟩],
       observation (s.pc + 4 + 4) (s.pc + 4 + 4 + 4) s.sp s.sp,
       observation (s.pc + 4 + 4 + 4) (runDecoded pendingTest s).pc s.sp (runDecoded pendingTest s).sp] := by
  have read (u : State) (access : u.mem.canRead (u.readReg64 .x19 + 124) 1 = true) :
      runDecoded [.ldr .W32 .B8 false .x9 (.Offset .x19 124)] u =
        (u.writeReg64 .x9 ((u.mem.read8 (u.readReg64 .x19 + 124)).zeroExtend 64)).advancePC := by
    simp [runDecoded,execInstWithSvc,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,
      MemWidth.bytes,Memory.readSized,State.writeReg,State.writeReg64]
    intro denied
    exact Bool.noConfusion (access.symm.trans denied)
  have reduced : runDecoded pendingTest s =
      runDecoded [.addSubImm .W32 .SUBS .xzr .x9 1 false,.bCond .NE 500]
        ((s.writeReg64 .x19 (s.readReg64 .x0)).advancePC.writeReg64 .x9
        ((s.mem.read8 (s.readReg64 .x0 + 124)).zeroExtend 64)).advancePC := by
    rw [pendingTest,run_cons,move_effect,run_cons,read _ (by exact ok)]
    rfl
  rw [reduced,run_cons,pending_decoded,pendingTest,event_cons,move_effect,event_cons,
    read _ (by exact ok),event_cons,event_cons]
  rfl

end Discv5.OnWhoareyou.ARM64
