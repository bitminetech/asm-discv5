import Proofs.Discv5CandidateFindARM64Prepare
import Proofs.Discv5CandidateFindARM64Call

namespace Discv5.CandidateFind.ARM64

open Arm64 Discv5.Baseline Discv5.Reference.CandidateFind
open Discv5.Model.NodeCount.ARM64 (writeAt write_same write_other)
open Discv5.Model.NodeCount.ARM64 (write_read pc_read flags_read)
open Discv5.Model.Closer.ARM64 (compareFlags compare_carry)

set_option maxRecDepth 5500
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

def guardTrace (s : State) : List Access :=
  [⟨sitePC s.pc 10, some (countAddress s, 8), none⟩, event s.pc 11, event s.pc 12]

def probeTrace (s : State) (index : Nat) : List Access :=
  [event s.pc 13, event s.pc 14, event s.pc 15, event s.pc 16, event s.pc 17, event s.pc 18,
   event s.pc 19] ++ compareEvents s.pc (slotAddress (lookup s) index) (needle s) ++ [event s.pc 20] ++
  if idMatches (request s) (slotData s) index then [event s.pc 23, event s.pc 24]
  else [event s.pc 21, event s.pc 22]

theorem read_guard {initial s : State} (entry : Entry initial) {i : Nat}
    (ready : LoopState initial s 10 i) (within : i ≤ count initial) :
    ∃ t, Replay initial.pc (returnPC initial) s (guardTrace initial) t ∧
      LoopState initial t (if i < count initial then 13 else 25) i := by
  have address : s.readReg64 (.gpr 19) + 48#64 = countAddress initial := by
    rw [ready.lookupReg]
    rfl
  have permit : s.mem.canRead (countAddress initial) 8 = true := by
    rw [ready.cursor.mem]
    exact (count_spill entry).1
  have p10 := ready.cursor.loadWordAt (j := 11) entry 9 19 48 (countAddress initial)
    (by decide) (by decide) address permit rfl rfl
  let a := writeAt s 9 (s.mem.read64 (countAddress initial)) (sitePC initial.pc 11)
  have sa : Cursor initial 11 a := p10.2
  have p11 := compareAt entry sa
  let b := (a.setPState (compareFlags (a.readReg64 (.gpr 21)) (a.readReg64 (.gpr 9)))).setPC
    (sitePC initial.pc 12)
  have sb : Cursor initial 12 b := p11.2
  have aIndex : a.readReg64 (.gpr 21) = BitVec.ofNat 64 i :=
    (write_other s 9 21 _ _ (by decide)).trans ready.indexReg
  have aCount : a.readReg64 (.gpr 9) = initial.mem.read64 (countAddress initial) := by
    rw [write_same s 9 _ _ (by decide), ready.cursor.mem]
    exact (count_spill entry).2
  have carry : b.pstate.c = decide (count initial ≤ i) := by
    change (compareFlags (a.readReg64 (.gpr 21)) (a.readReg64 (.gpr 9))).c = _
    rw [compare_carry, aIndex, aCount, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by have := entry.countLimit; unfold capacity at *; omega)]
    rfl
  by_cases inside : i < count initial
  · have test : b.pstate.c = false := by simp [carry, show ¬ count initial ≤ i by omega]
    have p12 := sb.csAt (j := 13) entry 52 false rfl test rfl
    refine ⟨_, p10.1.append (p11.1.append p12.1), ?_⟩
    rw [if_pos inside]
    refine ⟨p12.2, ?_, ?_, ?_⟩
    all_goals simp [b, a, pc_read, flags_read, write_read]
    · exact ready.lookupReg
    · exact ready.needleReg
    · exact ready.indexReg
  · have test : b.pstate.c = true := by simp [carry, show count initial ≤ i by omega]
    have p12 := sb.csAt (j := 25) entry 52 true rfl test rfl
    refine ⟨_, p10.1.append (p11.1.append p12.1), ?_⟩
    rw [if_neg inside]
    refine ⟨p12.2, ?_, ?_, ?_⟩
    all_goals simp [b, a, pc_read, flags_read, write_read]
    · exact ready.lookupReg
    · exact ready.needleReg
    · exact ready.indexReg

theorem probe {initial s : State} (callee : CheckedCompare) (entry : Entry initial) {i : Nat}
    (listed : i < count initial) (ready : LoopState initial s 13 i) :
    ∃ t, Replay initial.pc (returnPC initial) s (probeTrace initial i) t ∧
      (if idMatches (request initial) (slotData initial) i then
        Cursor initial 26 t ∧ t.readReg64 .x0 = slotAddress (lookup initial) i
       else LoopState initial t 10 (i + 1)) := by
  let slot := slotAddress (lookup initial) i
  have p13 := ready.cursor.constantAt (j := 14) entry 17 112 (by decide) (by decide) rfl rfl
  let a := writeAt s 17 112#64 (sitePC initial.pc 14)
  have ca : Cursor initial 14 a := p13.2
  have p14 := maddAt entry ca
  let b := writeAt a 22 (a.readReg64 (.gpr 19) + a.readReg64 (.gpr 21) * a.readReg64 (.gpr 17))
    (sitePC initial.pc 15)
  have cb : Cursor initial 15 b := p14.2
  have p15 := cb.addAt (j := 16) entry 22 22 56 (by decide) (by decide) rfl rfl
  let c := writeAt b 22 (b.readReg64 (.gpr 22) + 56#64) (sitePC initial.pc 16)
  have cc : Cursor initial 16 c := p15.2
  have p16 := cc.moveAt (j := 17) entry 0 22 (by decide) (by decide) rfl rfl
  let d := writeAt c 0 (c.readReg64 (.gpr 22)) (sitePC initial.pc 17)
  have cd : Cursor initial 17 d := p16.2
  have p17 := cd.moveAt (j := 18) entry 1 20 (by decide) (by decide) rfl rfl
  let e := writeAt d 1 (d.readReg64 (.gpr 20)) (sitePC initial.pc 18)
  have ce : Cursor initial 18 e := p17.2
  have p18 := ce.constantAt (j := 19) entry 2 32 (by decide) (by decide) rfl rfl
  let f := writeAt e 2 32#64 (sitePC initial.pc 19)
  have cf : Cursor initial 19 f := p18.2
  have address : c.readReg64 (.gpr 22) = slot := by
    simp [c, b, a, write_read, ready.lookupReg, ready.indexReg]
    unfold slot slotAddress arrayOffset slotSize
    rw [BitVec.add_assoc, BitVec.add_comm (_ * _) 56#64]
    change s.readReg64 (.gpr 19) + (56#64 + s.readReg64 (.gpr 21) * 112#64) = _
    rw [ready.lookupReg, ready.indexReg]
    change lookup initial + (BitVec.ofNat 64 56 + BitVec.ofNat 64 i * BitVec.ofNat 64 112) = _
    rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  have fLeft : f.readReg64 .x0 = slot := by
    simp [f, e, d, write_read]
    exact address
  have fRight : f.readReg64 .x1 = needle initial := by
    simp [f, e, d, c, b, a, write_read]
    exact ready.needleReg
  have fLength : f.readReg64 .x2 = 32#64 := write_same e 2 _ _ (by decide)
  obtain ⟨u, compared, cu, result, high⟩ := call_compare callee entry cf i listed fLeft fRight fLength
  have called := p13.1.append (p14.1.append (p15.1.append (p16.1.append (p17.1.append (p18.1.append compared)))))
  have u22 : u.readReg64 (.gpr 22) = slot := by
    rw [high 22 (by decide) (by decide)]
    simp [f, e, d, write_read]
    exact address
  have decision : (!(u.readReg64 .x0 == 0#64)) = idMatches (request initial) (slotData initial) i := by
    rw [result]
    unfold idMatches identifierSize Discv5.Reference.byteEqual
    split <;> rfl
  cases matched : idMatches (request initial) (slotData initial) i
  · have p20 := cu.cbnzAt (j := 21) entry 12 false rfl (decision.trans matched) rfl
    let v := u.setPC (sitePC initial.pc 21)
    have cv : Cursor initial 21 v := p20.2
    have p21 := cv.addAt (j := 22) entry 21 21 1 (by decide) (by decide) rfl rfl
    let w := writeAt v 21 (v.readReg64 (.gpr 21) + 1#64) (sitePC initial.pc 22)
    have cw : Cursor initial 22 w := p21.2
    have p22 := cw.jumpAt (j := 10) entry (-48#64) rfl rfl
    refine ⟨_, ?_, ⟨p22.2, ?_, ?_, ?_⟩⟩
    · simpa [probeTrace, matched, event, List.append_assoc] using
        called.append (p20.1.append (p21.1.append p22.1))
    · simp [w, v, pc_read, write_read]
      change u.readReg64 (.gpr 19) = _
      rw [high 19 (by decide) (by decide)]
      simp [f, e, d, c, b, a, write_read]
      exact ready.lookupReg
    · simp [w, v, pc_read, write_read]
      change u.readReg64 (.gpr 20) = _
      rw [high 20 (by decide) (by decide)]
      simp [f, e, d, c, b, a, write_read]
      exact ready.needleReg
    · simp [w, v, pc_read, write_read]
      change u.readReg64 (.gpr 21) + 1#64 = _
      rw [high 21 (by decide) (by decide)]
      simp [f, e, d, c, b, a, write_read]
      change s.readReg64 (.gpr 21) + 1#64 = _
      rw [ready.indexReg]
      exact (BitVec.ofNat_add i 1).symm
  · have p20 := cu.cbnzAt (j := 23) entry 12 true rfl (decision.trans matched) rfl
    let v := u.setPC (sitePC initial.pc 23)
    have cv : Cursor initial 23 v := p20.2
    have p23 := cv.moveAt (j := 24) entry 0 22 (by decide) (by decide) rfl rfl
    let w := writeAt v 0 (v.readReg64 (.gpr 22)) (sitePC initial.pc 24)
    have cw : Cursor initial 24 w := p23.2
    have p24 := cw.jumpAt (j := 26) entry 8 rfl rfl
    refine ⟨_, ?_, ⟨p24.2, ?_⟩⟩
    · simpa [probeTrace, matched, event, List.append_assoc] using
        called.append (p20.1.append (p23.1.append p24.1))
    · simp [w, v, pc_read, write_read]
      exact u22

end Discv5.CandidateFind.ARM64
