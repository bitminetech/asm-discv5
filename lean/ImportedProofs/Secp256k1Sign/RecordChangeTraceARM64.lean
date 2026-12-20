import ImportedProofs.Secp256k1Sign.RecordChangePrepareARM64
import ImportedProofs.Secp256k1Sign.RecordChangeChooseARM64
import ImportedProofs.Secp256k1Sign.RecordChangeSuccessARM64
import ImportedProofs.Secp256k1Sign.RecordChangeUndoARM64
import ImportedProofs.Secp256k1Sign.RecordChangePreserveARM64
import ImportedProofs.Secp256k1Sign.RecordPublicARM64
import Proofs.HMACSHA256.ARM64FrameTrace

namespace Discv5.RecordChange.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append frameEnterEvents frameReturnEvents
  save_code_events restore_code_events saveCode enteredState enter_code)
open Crypto.X25519.Mul.ARM64 (mov)
open Discv5.Baseline (Address)
open Discv5.RecordBuild.ARM64 (observation read_word)
open Discv5.IDVerify.ARM64 (move_effect address_effect run_cons)

set_option maxRecDepth 34000
set_option maxHeartbeats 3600000

theorem event_cons (ins : Instr) (ops : List Instr) (s : State) :
    decodedEvents (ins :: ops) s =
      observation s.pc (runDecoded [ins] s).pc s.sp (runDecoded [ins] s).sp (dataAccesses ins s) ::
        decodedEvents ops (runDecoded [ins] s) := rfl

theorem call_events (s : State) (base : Address) (e : Call)
    (pc : s.pc = base + BitVec.ofNat 64 (site e)) :
    decodedEvents [branch e] s =
      [observation (base + BitVec.ofNat 64 (site e)) (base - BitVec.ofNat 64 (distance e)) s.sp s.sp] := by
  rw [event_cons,call_effect e base s pc]
  change [observation s.pc _ s.sp s.sp] = _
  rw [pc];rfl

theorem adjust_events (s : State) (up : Bool)
    (read : s.mem.canRead (s.readReg64 .x20 + 104) 8 = true)
    (write : s.mem.canWrite (s.readReg64 .x20 + 104) 8 = true) :
    decodedEvents (adjust (op up)) s =
      [observation s.pc (s.pc+4) s.sp s.sp [⟨false,s.readReg64 .x20 + 104,8⟩],
       observation (s.pc+4) (s.pc+4+4) s.sp s.sp,
       observation (s.pc+4+4) (s.pc+4+4+4) s.sp s.sp [⟨true,s.readReg64 .x20 + 104,8⟩]] := by
  have load : runDecoded [.ldr .W64 .X64 false .x9 (.Offset .x20 104)] s =
      (s.writeReg64 .x9 (s.mem.read64 (s.readReg64 .x20 + 104))).advancePC :=
    read_word s 9 20 104 (by decide) read
  rw [adjust,event_cons,load,event_cons,adjust_reg,event_cons,adjust_store _ (by exact write)]
  rfl

theorem entry_events (s : State)
    (key : s.mem.canRead (s.readReg64 .x19 + 16) 8 = true)
    (value : s.mem.canRead (s.readReg64 .x19 + 40) 8 = true) :
    decodedEvents entryArgs s =
      [observation s.pc (s.pc+4) s.sp s.sp,
       observation (s.pc+4) (s.pc+4+4) s.sp s.sp,
       observation (s.pc+4+4) (s.pc+4+4+4) s.sp s.sp [⟨false,s.readReg64 .x19 + 16,8⟩],
       observation (s.pc+4+4+4) (s.pc+4+4+4+4) s.sp s.sp,
       observation (s.pc+4+4+4+4) (s.pc+4+4+4+4+4) s.sp s.sp [⟨false,s.readReg64 .x19 + 40,8⟩]] := by
  rw [entryArgs,event_cons,move_effect,event_cons,address_effect,event_cons]
  unfold Reg.x2 Reg.x4 Reg.x19
  rw [read_word _ 2#5 19#5 16 (by decide) (by exact key),event_cons,address_effect,event_cons,
    read_word _ 4#5 19#5 40 (by decide) (by exact value)]
  rfl

theorem dispatch_events (s : State) (base : Address) (pc : s.pc = base + 64)
    (read : s.mem.canRead (s.readReg64 .x19 + 8) 8 = true) :
    decodedEvents (selectEvent ++ [.bCond .NE 20]) s =
      [observation s.pc (s.pc+4) s.sp s.sp [⟨false,s.readReg64 .x19 + 8,8⟩],
       observation (s.pc+4) (s.pc+4+4) s.sp s.sp,
       observation (s.pc+4+4) (base + (if kind s = 4#64 then 76 else 92)) s.sp s.sp] := by
  obtain ⟨ip,_,_,stack,_⟩ := dispatch_effect s base pc read
  have load : runDecoded [.ldr .W64 .X64 false .x9 (.Offset .x19 8)] s =
      (s.writeReg64 .x9 (kind s)).advancePC := read_word s 9 19 8 (by decide) read
  have obs : decodedEvents (selectEvent ++ [.bCond .NE 20]) s =
      [observation s.pc (s.pc+4) s.sp s.sp [⟨false,s.readReg64 .x19 + 8,8⟩],
       observation (s.pc+4) (s.pc+4+4) s.sp s.sp,
       observation (s.pc+4+4) (dispatch s).pc s.sp (dispatch s).sp] := by
    dsimp only [dispatch,selectEvent,List.cons_append,List.nil_append]
    rw [run_cons,event_cons,load]
    rfl
  rw [obs,ip,stack]

end Discv5.RecordChange.ARM64
