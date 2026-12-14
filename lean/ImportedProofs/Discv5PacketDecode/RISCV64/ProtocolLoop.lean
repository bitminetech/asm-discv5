import ImportedProofs.Discv5PacketDecode.RISCV64.ProtocolBranch

namespace Discv5.PacketDecode.RISCV64

open Crypto.RISCV64
open Discv5.LogDistance.RISCV64 (Site)

set_option maxHeartbeats 8000000
set_option maxRecDepth 25000

def protocolEqual (s : CPU) (clear literal : Addr) (i : Nat) : Prop :=
  s.mem.read8 (clear + BitVec.ofNat 64 i) = s.mem.read8 (literal + BitVec.ofNat 64 i)

instance (s : CPU) (clear literal : Addr) (i : Nat) : Decidable (protocolEqual s clear literal i) :=
  inferInstanceAs (Decidable (s.mem.read8 _ = s.mem.read8 _))

def protocolStable (a b : CPU) : Prop :=
  a.mem = b.mem ∧ ∀ r, r ≠ 5#5 → r ≠ 17#5 → r ≠ 28#5 → r ≠ 29#5 → a.reg r = b.reg r

theorem protocolStable.trans {a b c : CPU} (ab : protocolStable a b) (bc : protocolStable b c) :
    protocolStable a c :=
  ⟨ab.1.trans bc.1, fun r h5 h17 h28 h29 => (ab.2 r h5 h17 h28 h29).trans (bc.2 r h5 h17 h28 h29)⟩

def compareBody (linked : LinkedImage) := protocolByteSites linked ++ [protocolCompareSite]
def compareSites (linked : LinkedImage) (pass : Bool) :=
  if pass then compareBody linked ++ protocolContinueSites else compareBody linked

def scanSites (linked : LinkedImage) (test : Nat → Bool) (i : Nat) : Nat → List Site
  | 0 => compareSites linked (test i)
  | k+1 => if test i then compareSites linked true ++ scanSites linked test (i+1) k
      else compareSites linked false

theorem protocol_iteration {linked : LinkedImage} {s : CPU} {i : Nat} (small : i < 6)
    (pc : s.pc = linkedAddress linked + 168#64)
    (index : s.reg 5 = BitVec.ofNat 64 i)
    (loaded : WrapperLoaded linked (linkedAddress linked) s.mem)
    (x : s.mem.canExec (linkedAddress linked) fetchExtent = true)
    (clear : (Access.read (s.reg 22 + BitVec.ofNat 64 i) .byte).permitted s.mem = true)
    (literal : (Access.read (s.reg 7 + BitVec.ofNat 64 i) .byte).permitted s.mem = true) :
    ∃ block out, LogicalLocalPath linked (linkedAddress linked) s block out ∧ protocolStable out s ∧
      block = compareSites linked (decide (protocolEqual s (s.reg 22) (s.reg 7) i)) ∧
      (if protocolEqual s (s.reg 22) (s.reg 7) i then
        out.pc = linkedAddress linked + (if i + 1 < 6 then 168#64 else 196#64) ∧
        out.reg 5 = BitVec.ofNat 64 (i + 1)
      else out.pc = linkedAddress linked + 540#64) := by
  have b := protocol_byte_executed pc loaded x (index.symm ▸ clear) (index.symm ▸ literal)
  let selected := protocolByte s
  have bytes : selected.mem = s.mem := protocol_byte_memory s
  have a := protocol_compare_executed b.2 (bytes.symm ▸ loaded) (bytes.symm ▸ x)
  have compare := protocol_compare_shape b.2
  have shape := protocol_byte_registers s
  have sameIndex : selected.reg 5 = BitVec.ofNat 64 i := (shape.2.2 5 (by decide) (by decide)).trans index
  let compared := protocolCompare selected
  have stableCompare : protocolStable compared s := by
    refine ⟨compare.2.2.trans bytes, fun r h5 h17 h28 h29 => ?_⟩
    have eq : compared.reg r = selected.reg r :=
      congrArg (fun regs => ({selected with regs := regs} : CPU).reg r) compare.2.1
    exact eq.trans (shape.2.2 r h28 h29)
  have equivalence : selected.reg 28 = selected.reg 29 ↔ protocolEqual s (s.reg 22) (s.reg 7) i := by
    unfold protocolEqual
    rw [shape.1, shape.2.1, index]
    constructor
    · intro matchBytes
      apply BitVec.eq_of_toNat_eq
      have left := (s.mem.read8 (s.reg 22 + BitVec.ofNat 64 i)).isLt
      have right := (s.mem.read8 (s.reg 7 + BitVec.ofNat 64 i)).isLt
      have same := congrArg BitVec.toNat matchBytes
      simp at same
      change (s.mem.read8 (s.reg 22 + BitVec.ofNat 64 i)).toNat % (2^64) =
        (s.mem.read8 (s.reg 7 + BitVec.ofNat 64 i)).toNat % (2^64) at same
      rw [Nat.mod_eq_of_lt (Nat.lt_trans left (by decide : 2^8 < 2^64)),
        Nat.mod_eq_of_lt (Nat.lt_trans right (by decide : 2^8 < 2^64))] at same
      exact same
    · intro matchBytes
      rw [matchBytes]
  by_cases matched : protocolEqual s (s.reg 22) (s.reg 7) i
  · have atNext : compared.pc = linkedAddress linked + 188#64 :=
      compare.1.trans (if_pos (equivalence.mpr matched))
    have c := protocol_continue_executed atNext (stableCompare.1.symm ▸ loaded)
      (stableCompare.1.symm ▸ x)
    have next := protocol_continue_shape atNext
    have register : compared.reg 5 = selected.reg 5 :=
      congrArg (fun regs => ({selected with regs := regs} : CPU).reg 5) compare.2.1
    have increment : compared.reg 5 + 1#64 = BitVec.ofNat 64 (i + 1) := by
      rw [register, sameIndex, BitVec.ofNat_add]
    have count : (compared.reg 5 + 1#64).toNat = i + 1 := by
      rw [increment, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine ⟨_, _, (b.1.append a).append c, ?_, by rw [decide_eq_true matched]; rfl, ?_⟩
    · exact protocolStable.trans ⟨next.2.1, fun r h5 h17 _ _ => next.2.2.2 r h5 h17⟩ stableCompare
    · rw [if_pos matched]
      refine ⟨next.1.trans ?_, next.2.2.1.trans increment⟩
      rw [count]
      split <;> rw [BitVec.add_comm]
  · refine ⟨_, _, b.1.append a, stableCompare, by rw [decide_eq_false matched]; rfl, ?_⟩
    rw [if_neg matched]
    exact compare.1.trans (if_neg (fun h => matched (equivalence.mp h)))

def protocolRange (s : CPU) (clear literal : Addr) (start : Nat) : Prop :=
  ∀ i, start ≤ i → i < 6 → protocolEqual s clear literal i

theorem protocol_loop {linked : LinkedImage} {s : CPU} {i remaining : Nat}
    (count : i + (remaining + 1) = 6)
    (pc : s.pc = linkedAddress linked + 168#64)
    (index : s.reg 5 = BitVec.ofNat 64 i)
    (loaded : WrapperLoaded linked (linkedAddress linked) s.mem)
    (x : s.mem.canExec (linkedAddress linked) fetchExtent = true)
    (readable : ∀ j, i ≤ j → j < 6 →
      (Access.read (s.reg 22 + BitVec.ofNat 64 j) .byte).permitted s.mem = true ∧
      (Access.read (s.reg 7 + BitVec.ofNat 64 j) .byte).permitted s.mem = true)
    (test : Nat → Bool) (rep : ∀ j, i ≤ j → j < 6 →
      test j = decide (protocolEqual s (s.reg 22) (s.reg 7) j)) :
    ∃ out, LogicalLocalPath linked (linkedAddress linked) s (scanSites linked test i remaining) out ∧
      protocolStable out s ∧
      ((protocolRange s (s.reg 22) (s.reg 7) i ∧ out.pc = linkedAddress linked + 196#64) ∨
       (¬ protocolRange s (s.reg 22) (s.reg 7) i ∧ out.pc = linkedAddress linked + 540#64)) := by
  induction remaining generalizing s i with
  | zero =>
    have small : i < 6 := by omega
    have read := readable i (Nat.le_refl _) small
    obtain ⟨block,out,path,stable,shape,result⟩ := protocol_iteration small pc index loaded x read.1 read.2
    rw [scanSites, rep i (by omega) small, ← shape]
    refine ⟨out,path,stable,?_⟩
    by_cases matched : protocolEqual s (s.reg 22) (s.reg 7) i
    · rw [if_pos matched, if_neg (show ¬ i + 1 < 6 by omega)] at result
      exact Or.inl ⟨fun j lower upper => (show j = i by omega) ▸ matched, result.1⟩
    · rw [if_neg matched] at result
      exact Or.inr ⟨fun h => matched (h i (Nat.le_refl _) small), result⟩
  | succ left ih =>
    have small : i < 6 := by omega
    have read := readable i (Nat.le_refl _) small
    obtain ⟨block,next,path,stable,shape,result⟩ := protocol_iteration small pc index loaded x read.1 read.2
    by_cases matched : protocolEqual s (s.reg 22) (s.reg 7) i
    · have passes : test i = true := (rep i (by omega) small).trans (decide_eq_true matched)
      rw [scanSites, if_pos passes]
      rw [decide_eq_true matched] at shape
      rw [← shape]
      rw [if_pos matched, if_pos (show i + 1 < 6 by omega)] at result
      have regClear : next.reg 22 = s.reg 22 := stable.2 22 (by decide) (by decide) (by decide) (by decide)
      have regLiteral : next.reg 7 = s.reg 7 := stable.2 7 (by decide) (by decide) (by decide) (by decide)
      have readNext : ∀ j, i + 1 ≤ j → j < 6 →
          (Access.read (next.reg 22 + BitVec.ofNat 64 j) .byte).permitted next.mem = true ∧
          (Access.read (next.reg 7 + BitVec.ofNat 64 j) .byte).permitted next.mem = true := by
        intro j lower upper
        rw [regClear, regLiteral, stable.1]
        exact readable j (by omega) upper
      obtain ⟨out,rest,stableOut,verdict⟩ := ih (show i + 1 + (left + 1) = 6 by omega)
        (result.1) result.2 (stable.1.symm ▸ loaded) (stable.1.symm ▸ x) readNext (by
          intro j lower upper
          rw [regClear, regLiteral, rep j (by omega) upper]
          apply decide_eq_decide.mpr
          unfold protocolEqual
          rw [stable.1])
      refine ⟨out,path.append rest,stableOut.trans stable,?_⟩
      have sameRange : protocolRange next (next.reg 22) (next.reg 7) (i+1) ↔
          protocolRange s (s.reg 22) (s.reg 7) i := by
        unfold protocolRange protocolEqual at *
        rw [regClear, regLiteral, stable.1]
        constructor
        · intro suffix j lower upper
          by_cases front : j = i
          · subst j; exact matched
          · exact suffix j (by omega) upper
        · intro all j lower upper
          exact all j (by omega) upper
      rcases verdict with yes | no
      · exact Or.inl ⟨sameRange.mp yes.1, yes.2⟩
      · exact Or.inr ⟨fun all => no.1 (sameRange.mpr all), no.2⟩
    · rw [if_neg matched] at result
      have failed : test i = false := (rep i (by omega) small).trans (decide_eq_false matched)
      rw [decide_eq_false matched] at shape
      rw [scanSites, failed, if_neg (by decide : ¬false = true), ← shape]
      exact ⟨next,path,stable,Or.inr ⟨fun h => matched (h i (Nat.le_refl _) small), result⟩⟩

end Discv5.PacketDecode.RISCV64
