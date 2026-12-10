import Reference.Discv5SessionPut
import Proofs.Discv5SessionPutARM64Image
import Proofs.Discv5CloserARM64
namespace Discv5.SessionPut.ARM64
set_option linter.unusedSimpArgs false
open Arm64 Discv5.SessionPut
open Discv5.Model.Closer.ARM64 (add_exact)

theorem add_one_result (x : BitVec 64) : (AddWithCarry64 x 1#64 false).1 = x + 1#64 := by
  exact add_exact x 1#64

theorem add_one_carry (x : BitVec 64) :
    (AddWithCarry64 x 1#64 false).2.c = decide (x = 0xffffffffffffffff#64) := by
  have bound := x.isLt
  let sum : BitVec 65 := (1#64).setWidth 65 + x.setWidth 65
  have sumNat : sum.toNat = 1 + x.toNat := by
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  change (0#65 + ((1#64).setWidth 65 + x.setWidth 65)).msb = _
  rw [BitVec.zero_add]
  change sum.msb = _
  rw [BitVec.msb_eq_decide, sumNat]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    omega
  · intro h
    subst x
    decide

theorem arm_marker (x : BitVec 64) :
    (if (AddWithCarry64 x 1#64 false).2.c then 0xffffffffffffffff#64
     else (AddWithCarry64 x 1#64 false).1) = saturatedMarker x := by
  rw [add_one_result, add_one_carry]
  unfold saturatedMarker
  by_cases h : x = 0xffffffffffffffff#64 <;> simp [h]

/-- Exact ARM64 ADDS/CSINV execution for the marker register. -/
theorem marker_pair (s : State) (base : BitVec 64) :
    let p := Program.ofWords base []
    let s1 := p.evalInst (.addSubImm .W64 .ADDS (.gpr 9) (.gpr 9) 1 false) s
    let s2 := p.evalInst (.condSelect .W64 .CSINV (.gpr 9) (.gpr 9) .xzr .CC) s1
    s2.readReg64 (.gpr 9) = saturatedMarker (s.readReg64 (.gpr 9)) := by
  simp [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, execCondSelect, evalAddSub,
    ConditionHolds, State.readReg, State.writeReg, State.readReg64, State.writeReg64,
    State.advancePC, State.setPState, RegFile.read, RegFile.write,
    add_one_result, add_one_carry, saturatedMarker]
  split <;> simp_all

/-- The modeled image contains the same pair at the marker update. -/
theorem marker_pair_decode :
    decode Image.arm64Words[49]! = some (.addSubImm .W64 .ADDS (.gpr 9) (.gpr 9) 1 false) ∧
    decode Image.arm64Words[50]! = some (.condSelect .W64 .CSINV (.gpr 9) (.gpr 9) .xzr .CC) := by
  decide +kernel


open Discv5.Baseline

theorem marker_replay {base stop : Address} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = sitePC base (49 : Site))
    (stop49 : sitePC base (49 : Site) ≠ stop)
    (stop50 : sitePC base (50 : Site) ≠ stop) :
    let a : Instr := .addSubImm .W64 .ADDS (.gpr 9) (.gpr 9) 1 false
    let b : Instr := .condSelect .W64 .CSINV (.gpr 9) (.gpr 9) .xzr .CC
    let u := (program base).evalInst a s
    let t := (program base).evalInst b u
    Replay base stop s [observe s a, observe u b] t ∧
      t.readReg64 (.gpr 9) = saturatedMarker (s.readReg64 (.gpr 9)) := by
  dsimp only
  let a : Instr := .addSubImm .W64 .ADDS (.gpr 9) (.gpr 9) 1 false
  let b : Instr := .condSelect .W64 .CSINV (.gpr 9) (.gpr 9) .xzr .CC
  let u := (program base).evalInst a s
  have da : instructions[49]! = a := by decide +kernel
  have db : instructions[50]! = b := by decide +kernel
  have f1 : (program base).fetchMem s.mem s.pc = some a := by
    rw [pc]
    simpa only [da] using fetch_image loaded (49 : Site)
  have upc : u.pc = sitePC base (50 : Site) := by
    simp [u, a, program, Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub,
      State.advancePC, State.setPC, State.writeReg, State.writeReg64, State.setPState, pc, sitePC]
    bv_omega
  have umem : u.mem = s.mem := by
    simp [u, a, program, Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub,
      State.advancePC, State.setPC, State.writeReg, State.writeReg64, State.setPState]
  have urun : u.status = .Running := by
    simpa [u, a, program, Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub,
      State.advancePC, State.setPC, State.writeReg, State.writeReg64, State.setPState] using running
  have f2 : (program base).fetchMem u.mem u.pc = some b := by
    rw [upc, umem]
    simpa only [db] using fetch_image loaded (50 : Site)
  constructor
  · exact .next running (pc ▸ stop49) f1 (.next urun (upc ▸ stop50) f2 (.done _))
  · exact marker_pair s base

end Discv5.SessionPut.ARM64
