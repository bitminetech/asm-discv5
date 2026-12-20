import ImportedProofs.Secp256k1Sign.RecordStatusARM64

namespace Discv5.RecordBuild.ARM64
open Arm64 Crypto.ARM64.Imported
open Discv5.IDVerify.ARM64 (address_effect run_cons)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Discv5.Baseline (Address)

set_option maxRecDepth 40000
set_option maxHeartbeats 2800000

def storeLength : Instr := .str .X64 .x2 (.Offset .x19 184)

variable {s : State} {base : Address}

theorem store_length (write : s.mem.canWrite (s.readReg64 .x19 + 184#64) 8 = true) :
    runDecoded [storeLength] s =
      (s.setMem (s.mem.write64 (s.readReg64 .x19 + 184) (s.readReg64 .x2))).advancePC := by
  simp [storeLength,runDecoded,execInstWithSvc,execStr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
    AddrMode.baseReg,MemWidth.bytes,Memory.writeSized,write]

theorem publish_call (l : LinkLayout) (pc : s.pc = base + 0x10c)
    (write : s.mem.canWrite (s.readReg64 .x19 + 184#64) 8 = true) :
    let t := runDecoded (publishArgs ++ [branch l .publish]) s
    t.pc = target l base .publish ∧ t.readReg64 .lr = base + 0x11c ∧
    t.status = s.status ∧ t.mem = s.mem.write64 (s.readReg64 .x19 + 184) (s.readReg64 .x2) ∧
    t.sp = s.sp ∧ t.readReg64 .x19 = s.readReg64 .x19 ∧ t.readReg64 .x0 = s.readReg64 .x19 + 192 ∧
    t.readReg64 .x1 = s.sp + 1808 ∧ t.readReg64 .x2 = s.readReg64 .x2 := by
  have setup : runDecoded publishArgs s = runDecoded
      [Crypto.P256.ModPow.ARM64.address .x0 .x19 192,Crypto.P256.ModPow.ARM64.address .x1 .sp 1808]
      (runDecoded [storeLength] s) := rfl
  have ip : (runDecoded publishArgs s).pc = base + BitVec.ofNat 64 (site .publish) := by
    rw [setup,store_length write,run_cons,address_effect,run_cons,address_effect]
    change s.pc + 4 + 4 + 4 = _
    simp [pc,site,BitVec.add_assoc]
  rw [Crypto.Poly1305.ARM64.run_append,call_effect _ _ _ _ ip,setup,store_length write,
    run_cons,address_effect,run_cons,address_effect]
  refine ⟨rfl,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  change s.pc + 4 + 4 + 4 + 4 = _
  simp [pc,BitVec.add_assoc]

theorem publish_events (l : LinkLayout) (pc : s.pc = base + 0x10c)
    (write : s.mem.canWrite (s.readReg64 .x19 + 184#64) 8 = true) :
    decodedEvents (publishArgs ++ [branch l .publish]) s =
      [observation s.pc (s.pc + 4) s.sp s.sp [⟨true,s.readReg64 .x19 + 184,8⟩],
       observation (s.pc+4) (s.pc+4+4) s.sp s.sp,
       observation (s.pc+4+4) (s.pc+4+4+4) s.sp s.sp,
       observation (s.pc+4+4+4) (target l base .publish) s.sp s.sp] := by
  let t := runDecoded [storeLength] s
  have raw : decodedEvents (publishArgs ++ [branch l .publish]) s =
      [observation s.pc t.pc s.sp t.sp [⟨true,s.readReg64 .x19 + 184,8⟩],
       observation t.pc (t.pc+4) t.sp t.sp,
       observation (t.pc+4) (t.pc+4+4) t.sp t.sp,
       observation (t.pc+4+4) (runDecoded (publishArgs ++ [branch l .publish]) s).pc t.sp t.sp] := rfl
  rw [raw,(publish_call l pc write).1]
  unfold t
  rw [store_length write]
  rfl

end Discv5.RecordBuild.ARM64
