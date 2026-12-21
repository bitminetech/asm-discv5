import ImportedProofs.Secp256k1Sign.InitClockARM64
import ImportedProofs.Secp256k1Sign.InitLimitInput
import Proofs.Discv5ChallengeFindARM64Control

namespace Discv5.Init.ARM64

open Discv5.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Discv5.IDVerify.ARM64 (run_cons address_effect move_effect)
open Discv5.RecordBuild.ARM64 (read_word)
open Discv5.Model.Closer.ARM64 (compareFlags)
open Crypto.Poly1305.ARM64 (run_append)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

theorem pair_load (s : State) (r : BitVec 5) (off : Address)
    (read : s.mem.canRead (s.readReg64 .x19 + off) 8 = true)
    (more : s.mem.canRead (s.readReg64 .x19 + (off + 8#64)) 8 = true) :
    runDecoded [.ldp .W64 false .x9 (.gpr r) (.Offset .x19 off)] s =
      ((s.writeReg64 .x9 (s.mem.read64 (s.readReg64 .x19 + off))).writeReg64 (.gpr r)
        (s.mem.read64 (s.readReg64 .x19 + (off + 8#64)))).advancePC := by
  simp [runDecoded,execInstWithSvc,execLdp,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
    AddrMode.baseReg,MemWidth.bytes,Memory.readSized,State.writeReg,BitVec.add_assoc,read,more]

theorem compare_select (s : State) (r : BitVec 5) :
    let v := s.readReg64 (.gpr r)
    let bound := s.readReg64 .x10
    let t := (s.setPState (compareFlags v bound)).advancePC
    runDecoded [.addSubShift .W64 .SUBS .xzr (.gpr r) .x10 .LSL 0,
      .condSelect .W64 .CSEL (.gpr r) (.gpr r) .x10 .LS] s =
        (t.writeReg64 (.gpr r) (clamp v bound)).advancePC := by
  intro v bound t
  have cmp : runDecoded [.addSubShift .W64 .SUBS .xzr (.gpr r) .x10 .LSL 0] s = t := by
    simp [runDecoded,execInstWithSvc,execAddSubShift,shiftVal,shift64,evalAddSub,State.readReg,
      State.writeReg,State.writeReg64,t,compareFlags,v,bound]
  have pick : (if ConditionHolds .LS t.pstate then t.readReg64 (.gpr r) else t.readReg64 .x10) =
      clamp v bound := by
    change (if !(ConditionHolds .HI (compareFlags v bound)) then v else bound) = _
    rw [Discv5.ChallengeFind.ARM64.compare_hi,clamp]
    by_cases h : bound.toNat < v.toNat
    · rw [if_pos (show bound < v from h)]; simp [h]
    · rw [if_neg (show ¬ bound < v from h)]; simp [h]
  rw [run_cons,cmp,← pick]
  rfl

theorem compare_flag (s : State) :
    let v := s.readReg64 .x9
    let t := (s.setPState (compareFlags v 0)).advancePC
    runDecoded [.addSubImm .W64 .SUBS .xzr .x9 0 false,
      .condSelect .W64 .CSINC .x9 .xzr .xzr .EQ] s =
        (t.writeReg64 .x9 (flag v)).advancePC := by
  intro v t
  have cmp : runDecoded [.addSubImm .W64 .SUBS .xzr .x9 0 false] s = t := rfl
  have pick : (if ConditionHolds .EQ t.pstate then (0 : Address) else 1) = flag v := by
    change (if (compareFlags v 0).z then (0 : Address) else 1) = _
    rw [show (compareFlags v 0).z = (v == 0) from Discv5.IPLAN.ARM64.cmp64_eq v 0,flag]
    simp
  rw [run_cons,cmp,← pick]
  rfl

end Discv5.Init.ARM64
