import ImportedProofs.Discv5PacketDecode.ARM64.Length
import Proofs.HMACSHA256.ARM64Return

namespace Discv5.PacketDecode.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.HMACSHA256.ARM64 (restoreCode restoreState return_code restored_register savedRegister)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

set_option maxRecDepth 12000
set_option maxHeartbeats 2500000

def leaveOps : List Instr := .addSubImm .W64 .ADD .sp .sp 1040 false :: restoreCode 96#64

def restoreBase (s : State) : State := (s.writeReg64 .sp (s.sp + 1040#64)).advancePC

theorem leave_checked (calls : CallWords) :
    checkStraightLine (fun addr => program addr calls) 612 leaveOps = true := rfl

theorem leave_effect (s : State) (aligned : (restoreBase s).spAligned = true)
    (stack : ∀ i : Fin 12, s.mem.canRead (s.sp + 1040#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    runDecoded leaveOps s = restoreState (restoreBase s) 96#64 := by
  have add : execInstWithSvc noSyscalls (.addSubImm .W64 .ADD .sp .sp 1040 false) s = restoreBase s := by
    simp [execInstWithSvc, execAddSubImm, evalAddSub, restoreBase, State.readReg64, State.readReg,
      AddWithCarry64, State.writeReg, State.writeReg64, BitVec.add_comm, BitVec.setWidth_add _ _ (by decide : 64 ≤ 65)]
  change runDecoded (restoreCode 96#64)
    (execInstWithSvc noSyscalls (.addSubImm .W64 .ADD .sp .sp 1040 false) s) = _
  rw [add]
  exact return_code _ _ aligned stack

theorem leave_linked {base copy ctr loadBE : Addr} {calls : CallWords} {s : State}
    (pc : s.pc = base + 612#64) (loaded : (program base calls).CodeLoaded s.mem)
    (live : s.status = .Running) (aligned : (restoreBase s).spAligned = true)
    (stack : ∀ i : Fin 12, s.mem.canRead (s.sp + 1040#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    LinkedExecution (imageAt base copy ctr loadBE calls) s (decodedEvents leaveOps s)
      (restoreState (restoreBase s) 96#64) := by
  have effect := leave_effect s aligned stack
  have done : (runDecoded leaveOps s).status = .Running := by
    rw [effect]
    exact live
  have steps := fragment (copy := copy) (ctr := ctr) (loadBE := loadBE) (leave_checked calls) pc loaded done
  rwa [effect] at steps

theorem restored_abi (initial s : State) (sp : s.sp = localBase initial)
    (saved : ∀ i : Fin 12, s.mem.read64 (s.sp + 1040#64 + BitVec.ofNat 64 (8 * i.val)) =
      initial.readReg64 (savedRegister i.val)) :
    let t := restoreState (restoreBase s) 96#64
    t.pc = initial.readReg64 .lr ∧ t.sp = initial.sp ∧ t.mem = s.mem ∧ t.status = s.status ∧
      t.readReg64 .x0 = s.readReg64 .x0 ∧ t.readReg64 .x18 = s.readReg64 .x18 ∧
      ∀ i : Fin 12, t.readReg64 (savedRegister i.val) = initial.readReg64 (savedRegister i.val) := by
  refine ⟨saved 1, ?_, rfl, rfl, ?_, ?_, fun i => (restored_register (restoreBase s) 96#64 i).trans (saved i)⟩
  · change s.sp + 1040#64 + 96#64 = initial.sp
    rw [sp, localBase]
    bv_omega
  · simp [restoreState, Crypto.HMACSHA256.ARM64.restoreRegs, restoreBase,
      State.setPC, State.advancePC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
  · simp [restoreState, Crypto.HMACSHA256.ARM64.restoreRegs, restoreBase,
      State.setPC, State.advancePC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]

end Discv5.PacketDecode.ARM64
