import ImportedProofs.Secp256k1Sign.RecordCryptoArgsARM64
import ImportedProofs.Secp256k1Sign.StatusARM64

namespace Discv5.RecordBuild.ARM64
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Discv5.Imported.Secp256k1Sign.Supplier (remap)
open Discv5.IDSign.ARM64 (compareKey test translate status_effect)
open Discv5.IDVerify.ARM64 (statusCode)

set_option maxRecDepth 48000
set_option maxHeartbeats 2400000

def statusOps (rc : BitVec 64) :=
  [compareKey,.bCond .NE 8] ++ (if rc = 4#64 then statusCode else []) ++ [.cbz .W64 true .x0 88]

variable {base : BitVec 64} {s : State}

theorem normalized (s : State) :
    runDecoded (statusOps (s.readReg64 .x0)) s =
      runDecoded [.cbz .W64 true .x0 88] (translate s) := by
  rw [statusOps,Crypto.Poly1305.ARM64.run_append,Crypto.Poly1305.ARM64.run_append]
  unfold translate test
  split <;> rfl

theorem status_branch (pc : s.pc = base + 0xbc) :
    let t := runDecoded (statusOps (s.readReg64 .x0)) s
    let rc := remap (s.readReg64 .x0)
    t.pc = base + (if rc = 0 then 0xcc else 0x120) ∧ t.mem = s.mem ∧ t.sp = s.sp ∧
      t.status = s.status ∧ t.readReg64 .x0 = rc ∧ t.readReg64 .x19 = s.readReg64 .x19 ∧
      t.readReg64 .x20 = s.readReg64 .x20 := by
  obtain ⟨result,ip,mem,sp,live⟩ := status_effect s
  have saved : (translate s).readReg64 .x19 = s.readReg64 .x19 ∧
      (translate s).readReg64 .x20 = s.readReg64 .x20 := by
    unfold translate
    rw [IDSign.ARM64.branch]
    split_ifs <;> exact ⟨rfl,rfl⟩
  have jump : runDecoded [.cbz .W64 true .x0 88] (translate s) =
      if (translate s).readReg64 .x0 == 0 then (translate s).advancePC
      else (translate s).setPC ((translate s).pc + 88) := by
    simp [runDecoded,execInstWithSvc,State.readReg]
  dsimp only
  rw [normalized,jump,result]
  split
  · rename_i yes
    rw [if_pos (eq_of_beq yes)]
    refine ⟨?_,mem,sp,live,result,saved⟩
    change (translate s).pc + 4 = _
    simp [ip,pc,BitVec.add_assoc]
  · rename_i no
    rw [if_neg (fun z => no (beq_iff_eq.mpr z))]
    refine ⟨?_,mem,sp,live,result,saved⟩
    change (translate s).pc + 88 = _
    simp [ip,pc,BitVec.add_assoc]

theorem status_events (pc : s.pc = base + 0xbc) :
    decodedEvents (statusOps (s.readReg64 .x0)) s =
      [observation s.pc (s.pc + 4) s.sp s.sp,
       observation (s.pc + 4) (if s.readReg64 .x0 = 4#64 then s.pc + 8 else s.pc + 12) s.sp s.sp] ++
      (if s.readReg64 .x0 = 4#64 then [observation (s.pc + 8) (s.pc + 12) s.sp s.sp] else []) ++
      [observation (s.pc + 12)
        (base + (if remap (s.readReg64 .x0) = 0 then 0xcc else 0x120)) s.sp s.sp] := by
  have final := (status_branch pc).1
  have branchPC : (test s).pc = if s.readReg64 .x0 = 4#64 then s.pc + 8 else s.pc + 12 := by
    rw [IDSign.ARM64.branch]
    split
    · change s.pc + 4 + 4 = _
      rw [BitVec.add_assoc];rfl
    · rfl
  have testSP : (test s).sp = s.sp := by rw [IDSign.ARM64.branch];split <;> rfl
  have front : decodedEvents [compareKey,.bCond .NE 8] s =
      [observation s.pc (s.pc + 4) s.sp s.sp,
       observation (s.pc + 4) (test s).pc s.sp (test s).sp] := rfl
  have middle : decodedEvents (if s.readReg64 .x0 = 4#64 then statusCode else []) (test s) =
      (if s.readReg64 .x0 = 4#64 then [observation (s.pc + 8) (s.pc + 12) s.sp s.sp] else []) := by
    split
    · rename_i yes
      rw [if_pos yes] at branchPC
      have h : decodedEvents statusCode (test s) =
          [observation (test s).pc ((test s).pc + 4) (test s).sp (test s).sp] := rfl
      rw [h,branchPC,testSP,BitVec.add_assoc];rfl
    · rfl
  have last : decodedEvents [.cbz .W64 true .x0 88] (translate s) =
      [observation (translate s).pc (runDecoded [.cbz .W64 true .x0 88] (translate s)).pc
        (translate s).sp (runDecoded [.cbz .W64 true .x0 88] (translate s)).sp] := rfl
  rw [← normalized,(status_effect s).2.1,final,(status_effect s).2.2.2.1,(status_branch pc).2.2.1] at last
  have before : runDecoded ([compareKey,.bCond .NE 8] ++
      (if s.readReg64 .x0 = 4#64 then statusCode else [])) s = translate s := by
    rw [Crypto.Poly1305.ARM64.run_append,translate]
    split <;> rfl
  rw [statusOps,Crypto.HMACSHA256.ARM64.decodedEvents_append,before,last,
    Crypto.HMACSHA256.ARM64.decodedEvents_append,front,branchPC,testSP]
  rw [show runDecoded [compareKey,.bCond .NE 8] s = test s from rfl,middle]

end Discv5.RecordBuild.ARM64
