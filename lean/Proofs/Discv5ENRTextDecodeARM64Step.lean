import Proofs.Discv5ENRTextDecodeARM64
import Proofs.Discv5IPLANARM64
import Proofs.Discv5CloserARM64

set_option linter.unusedSimpArgs false

namespace Discv5.ENRTextDecode.ARM64

open Arm64 Discv5.Baseline

def sitePC (base : Address) (i : Fin 104) : Address := base + BitVec.ofNat 64 (4 * i.val)

structure Cursor (base : Address) (i : Fin 104) (s : State) : Prop where
  loaded : ImageLoaded base s.mem
  running : s.status = .Running
  pc : s.pc = sitePC base i

def reg (s : State) (r : BitVec 5) : Address := s.readReg64 (.gpr r)

def set (s : State) (r : BitVec 5) (v pc : Address) : State :=
  (s.writeReg64 (.gpr r) v).setPC pc

theorem off_add (base : Address) (a b : Nat) :
    base + BitVec.ofNat 64 a + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem site_add (base : Address) (i j : Fin 104) (diff : BitVec 64)
    (same : BitVec.ofNat 64 (4 * i.val) + diff = BitVec.ofNat 64 (4 * j.val)) :
    sitePC base i + diff = sitePC base j := by
  unfold sitePC
  rw [BitVec.add_assoc, same]

theorem set_frame (s : State) (r : BitVec 5) (v pc : Address) (allowed : writable r) :
    Preserves s (set s r v pc) := by
  refine ⟨rfl, ?_⟩
  intro i untouched
  have notDest : i ≠ r := by
    intro eq
    subst i
    exact untouched allowed
  have general : r ≠ 31#5 := by
    intro eq
    subst r
    exact (by unfold writable; decide : ¬writable (31#5)) allowed
  simp [set, State.setPC, State.writeReg64, RegFile.read, RegFile.write, notDest, general]

theorem reg_set (s : State) (r q : BitVec 5) (v pc : Address) (rr : r ≠ 31#5) (qq : q ≠ 31#5) :
    reg (set s r v pc) q = if q = r then v else reg s q := by
  simp [reg, set, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, rr, qq]

theorem reg_set_same (s : State) (r : BitVec 5) (v pc : Address) (rr : r ≠ 31#5) :
    reg (set s r v pc) r = v := by rw [reg_set _ _ _ _ _ rr rr, if_pos rfl]

theorem reg_set_other (s : State) (r q : BitVec 5) (v pc : Address)
    (rr : r ≠ 31#5) (qq : q ≠ 31#5) (different : q ≠ r) :
    reg (set s r v pc) q = reg s q := by rw [reg_set _ _ _ _ _ rr qq, if_neg different]

theorem reg_pc (s : State) (q : BitVec 5) (pc : Address) : reg (s.setPC pc) q = reg s q := rfl
theorem reg_flags (s : State) (q : BitVec 5) (f : PState) : reg (s.setPState f) q = reg s q := rfl
theorem reg_mem (s : State) (q : BitVec 5) (m : Memory) : reg (s.setMem m) q = reg s q := rfl

theorem compare_eq64 (a b : Address) :
    ConditionHolds .EQ (AddWithCarry64 a (~~~b) true).2 = decide (a = b) := by
  exact Discv5.Model.Closer.ARM64.compare_zero a b

theorem compare_eq32 (a b : BitVec 32) :
    ConditionHolds .EQ (AddWithCarry32 a (~~~b) true).2 = decide (a = b) := by
  exact Discv5.IPLAN.ARM64.cmp32_eq a b

theorem compare_cs64 (a b : Address) :
    ConditionHolds .CS (AddWithCarry64 a (~~~b) true).2 = decide (b.toNat ≤ a.toNat) := by
  exact Discv5.Model.Closer.ARM64.compare_carry a b

theorem compare_cc64 (a b : Address) :
    ConditionHolds .CC (AddWithCarry64 a (~~~b) true).2 = decide (a.toNat < b.toNat) := by
  change (!ConditionHolds .CS (AddWithCarry64 a (~~~b) true).2) = _
  rw [compare_cs64]
  by_cases h : a.toNat < b.toNat
  · simp [h, Nat.not_le.mpr h]
  · simp [h, Nat.le_of_not_gt h]

theorem compare_cc32 (a b : BitVec 32) :
    ConditionHolds .CC (AddWithCarry32 a (~~~b) true).2 = decide (a.toNat < b.toNat) := by
  have maxA := a.isLt
  have maxB := b.isLt
  let sum := 1#33 + ((~~~b).setWidth 33 + a.setWidth 33)
  have sumNat : sum.toNat = 2^32 - b.toNat + a.toNat := by
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  change (!sum.msb) = _
  rw [BitVec.msb_eq_decide, sumNat]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

theorem add32 (a b : BitVec 32) :
    (AddWithCarry32 a b false).1 = a + b := by
  change (0#33 + (b.setWidth 33 + a.setWidth 33)).setWidth 32 = _
  rw [BitVec.zero_add, BitVec.setWidth_add _ _ (by decide)]
  simp [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 33), BitVec.add_comm]

theorem sub32 (a b : BitVec 32) :
    (AddWithCarry32 a (~~~b) true).1 = a - b := by
  change (1#33 + ((~~~b).setWidth 33 + a.setWidth 33)).setWidth 32 = a - b
  rw [BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_add _ _ (by decide)]
  simp only [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 33), BitVec.setWidth_eq]
  change 1#32 + (~~~b + a) = _
  rw [← BitVec.add_assoc, BitVec.add_comm (1#32) (~~~b), ← BitVec.neg_eq_not_add,
    BitVec.add_comm, ← BitVec.sub_eq_add_neg]

theorem linear {base : Address} {s : State} {i j : Fin 104}
    (atSite : Cursor base i s) (r : BitVec 5) (v : Address) (allowed : writable r)
    (obs : observe instructions[i.val]! s = ⟨s.pc, none, none⟩)
    (exec : (program base).evalInst instructions[i.val]! s = set s r v (sitePC base j)) :
    Retires base s [plain base (4 * i.val)] (set s r v (sitePC base j)) ∧
      Cursor base j (set s r v (sitePC base j)) := by
  refine ⟨retire_at atSite.loaded atSite.running i atSite.pc ?_ (set_frame s r v _ allowed) rfl exec,
    ⟨atSite.loaded, atSite.running, rfl⟩⟩
  rw [obs, atSite.pc]
  rfl

theorem flags {base : Address} {s : State} {i j : Fin 104}
    (atSite : Cursor base i s) (f : PState)
    (obs : observe instructions[i.val]! s = ⟨s.pc, none, none⟩)
    (exec : (program base).evalInst instructions[i.val]! s = (s.setPState f).setPC (sitePC base j)) :
    Retires base s [plain base (4 * i.val)] ((s.setPState f).setPC (sitePC base j)) ∧
      Cursor base j ((s.setPState f).setPC (sitePC base j)) := by
  refine ⟨retire_at atSite.loaded atSite.running i atSite.pc ?_ ⟨rfl, fun _ _ => rfl⟩ rfl exec,
    ⟨atSite.loaded, atSite.running, rfl⟩⟩
  rw [obs, atSite.pc]
  rfl

theorem jumped {base : Address} {s : State} {i : Fin 104}
    (atSite : Cursor base i s) (target : Address)
    (obs : observe instructions[i.val]! s = ⟨s.pc, none, none⟩)
    (exec : (program base).evalInst instructions[i.val]! s = s.setPC target) :
    Retires base s [plain base (4 * i.val)] (s.setPC target) := by
  refine retire_at atSite.loaded atSite.running i atSite.pc ?_ ⟨rfl, fun _ _ => rfl⟩ rfl exec
  rw [obs, atSite.pc]
  rfl

theorem branch {base : Address} {s : State} {i : Fin 104}
    (atSite : Cursor base i s) (yes no : Fin 104) (cc : CondCode) (disp : Address)
    (decoded : instructions[i.val]! = .bCond cc disp)
    (target : BitVec.ofNat 64 (4 * i.val) + disp = BitVec.ofNat 64 (4 * yes.val))
    (fall : BitVec.ofNat 64 (4 * i.val) + 4#64 = BitVec.ofNat 64 (4 * no.val))
    (take : Bool) (condition : ConditionHolds cc s.pstate = take) :
    let index := if take then yes else no
    let t := s.setPC (sitePC base index)
    Retires base s [plain base (4 * i.val)] t ∧ Cursor base index t := by
  refine ⟨jumped atSite _ (by rw [decoded]; rfl) ?_, ⟨atSite.loaded, atSite.running, rfl⟩⟩
  rw [decoded]
  change (if ConditionHolds cc s.pstate then s.setPC (s.pc + disp) else s.setPC (s.pc + 4#64)) = _
  rw [condition, atSite.pc, site_add _ _ _ _ target, site_add _ _ _ _ fall]
  cases take <;> rfl

theorem return_step {base : Address} {s : State} (start : Cursor base 84 s) :
    Retires base s [plain base 336] (s.setPC (link s)) :=
  jumped start _ rfl rfl

end Discv5.ENRTextDecode.ARM64
