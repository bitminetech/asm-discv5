import Proofs.Discv5EntrySetARM64Stack
import Proofs.Discv5EntrySet
import Proofs.Discv5MsgFieldARM64Step

namespace Discv5.EntrySet.ARM64

open Arm64 Discv5.Baseline
open Discv5.Model.Closer.ARM64 (compareFlags compare_zero compare_carry)
open Discv5.Bucket.ARM64 (Access)

def loadFinished (s : State) (dst : BitVec 5) (a : Address) : State :=
  (s.writeReg64 (.gpr dst) (s.mem.read8 a |>.zeroExtend 64)).advancePC

theorem eval_byte_index (s : State) (dst base offset : BitVec 5)
    (readable : s.mem.canRead (s.readReg64 (.gpr base) + s.readReg64 (.gpr offset)) 1 = true) :
    execInstWithSvc noSyscalls (.ldr .W32 .B8 false (.gpr dst) (.RegOffset (.gpr base) (.gpr offset) .UXTX 0)) s =
      loadFinished s dst (s.readReg64 (.gpr base) + s.readReg64 (.gpr offset)) := by
  simp [execInstWithSvc, evalAddrMode, extendVal, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, MemWidth.bytes, Memory.readSized, State.writeReg, State.writeReg64,
    State.advancePC, loadFinished, readable]

theorem eval_byte_at (s : State) (dst base : BitVec 5) (offset : Address)
    (readable : s.mem.canRead (s.readReg64 (.gpr base) + offset) 1 = true) :
    execInstWithSvc noSyscalls (.ldr .W32 .B8 false (.gpr dst) (.Offset (.gpr base) offset)) s =
      loadFinished s dst (s.readReg64 (.gpr base) + offset) := by
  simp [execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, MemWidth.bytes, Memory.readSized, State.writeReg, State.writeReg64,
    State.advancePC, loadFinished, readable]

def flags32 (a b : BitVec 32) : PState :=
  (AddWithCarry32 a (~~~b) true).2

private theorem subtract32 (a b : BitVec 32) : (AddWithCarry32 a (~~~b) true).1 = a - b := by
  change (1#33 + ((~~~b).setWidth 33 + a.setWidth 33)).setWidth 32 = _
  rw [BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_add _ _ (by decide)]
  simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 33), BitVec.setWidth_eq]
  change 1#32 + (~~~b + a) = _
  rw [← BitVec.add_assoc, BitVec.add_comm (1#32) (~~~b), ← BitVec.neg_eq_not_add,
    BitVec.add_comm, ← BitVec.sub_eq_add_neg]

theorem flags32_zero (a b : BitVec 32) : (flags32 a b).z = decide (a = b) := by
  change ((AddWithCarry32 a (~~~b) true).1 == 0#32) = _
  rw [subtract32]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro same
    have restored := congrArg (· + b) same
    change a - b + b = 0#32 + b at restored
    rwa [BitVec.sub_add_cancel, BitVec.zero_add] at restored
  · intro same
    simp [same]

theorem flags32_carry (a b : BitVec 32) : (flags32 a b).c = decide (b ≤ a) := by
  have maxA := a.isLt
  have maxB := b.isLt
  let sum := 1#33 + ((~~~b).setWidth 33 + a.setWidth 33)
  have sumNat : sum.toNat = 2^32 - b.toNat + a.toNat := by
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  change sum.msb = decide (b.toNat ≤ a.toNat)
  rw [BitVec.msb_eq_decide, sumNat]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

theorem eval_byte_compare (s : State) :
    execInstWithSvc noSyscalls (.addSubShift .W32 .SUBS .xzr (.gpr 14) (.gpr 15) .LSL 0) s =
      (s.setPState (flags32 (s.readReg32 (.gpr 14)) (s.readReg32 (.gpr 15)))).advancePC := by
  simp [execInstWithSvc, evalAddSub, shiftVal, shift32, State.readReg, State.readReg32, State.writeReg,
    State.setPState, State.writeReg64, flags32]

theorem site_add (base : Address) (source target : Site) (offset : Address)
    (distance : BitVec.ofNat 64 (4 * source.val) + offset = BitVec.ofNat 64 (4 * target.val)) :
    sitePC base source + offset = sitePC base target := by
  simpa only [sitePC, BitVec.add_assoc] using congrArg (base + ·) distance

theorem retire_branch {s u : State} (entry : Entry s)
    (loaded : ImageLoaded s.pc u.mem) (live : u.status = .Running)
    (i target next : Site) (pc : u.pc = sitePC s.pc i)
    (cond : CondCode) (offset : Address)
    (enc : instructions[i.val]! = .bCond cond offset)
    (jumpAddr : sitePC s.pc i + offset = sitePC s.pc target)
    (nextAddr : sitePC s.pc i + 4 = sitePC s.pc next) :
    Replay s.pc (continuation s) u [.caller ⟨sitePC s.pc i, none, none⟩]
      (u.setPC (sitePC s.pc (if ConditionHolds cond u.pstate then target else next))) := by
  have stepped : (program s.pc).evalInst instructions[i.val]! u =
      u.setPC (sitePC s.pc (if ConditionHolds cond u.pstate then target else next)) := by
    rw [enc]
    change (if ConditionHolds cond u.pstate then u.setPC (u.pc + offset) else u.setPC (u.pc + 4)) = _
    rw [pc, jumpAddr, nextAddr]
    split <;> rfl
  have fetched := retire_body entry i loaded live pc stepped
  rw [enc] at fetched
  change Replay s.pc (continuation s) u [.caller ⟨u.pc, none, none⟩] _ at fetched
  rwa [pc] at fetched

end Discv5.EntrySet.ARM64
