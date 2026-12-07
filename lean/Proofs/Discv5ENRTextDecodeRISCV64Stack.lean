import Proofs.Discv5ENRTextDecodeRISCV64Retire
import Proofs.Discv5BucketRISCV64Spills

noncomputable section

namespace Discv5.ENRTextDecode.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (Placement)
open Discv5.Bucket.RISCV64 (saveIndex patchWord OrdinaryWordWrite run_store_word add_immediate)

def siteAt (i : Fin 144) : Site := sites[i.val]'(by exact i.isLt)

theorem site_mem (i : Fin 144) : siteAt i ∈ sites :=
  List.getElem_mem i.isLt

structure ExecutionBoundary (place : Placement) (s : Machine) (base : Address) : Prop where
  fetch : FetchBoundary place s base
  loaded : CodeLoaded place base s
  multiply : (currentlyEnabled .Ext_M).run s = .ok true s
  zmmul : ∃ enabled, (currentlyEnabled .Ext_Zmmul).run s = .ok enabled s
  landingPads : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s

/-- A function-boundary monitor for replay. Successful steps retire the pinned
Sail instruction. The monitor stops before fetching at a caller continuation. -/
@[irreducible] def retireWithin (base : Address) : SailM Bool := fun s =>
  match s.regs.get? .PC with
  | none => EStateM.Result.ok false s
  | some pc =>
    if base.toNat ≤ pc.toNat ∧ pc.toNat < base.toNat + 440 then retireFetched.run s
    else .ok false s

theorem retireWithin_sound {base : Address} {s t : Machine}
    (step : (retireWithin base).run s = .ok true t) :
    (∃ pc, s.regs.get? .PC = some pc ∧ (textRegion base).Contains pc) ∧
      retireFetched.run s = .ok true t := by
  unfold EStateM.run retireWithin at step
  split at step
  · cases step
  · rename_i pc atPC
    split at step
    · rename_i inside
      exact ⟨⟨pc,atPC,inside⟩,step⟩
    · cases step

set_option maxRecDepth 2048 in
theorem retire_fetched {s after : Machine} {place : Placement} {base pc next : Address}
    {site : Site} (member : site ∈ sites) (boundary : ExecutionBoundary place s base)
    (atSite : pc = base + BitVec.ofNat 64 site.offset) (atPC : s.regs.get? .PC = some pc)
    (exec : (executeScalar site.scalar).run (put s .nextPC (pc + BitVec.ofNat 64 site.encoding.width)) =
      .ok (.Retire_Success ()) after) (atNext : after.regs.get? .nextPC = some next) :
    (retireWithin base).run s = .ok true (put after .PC next) := by
  have fetched := fetched_instruction boundary.fetch member boundary.loaded
    (atSite ▸ atPC) boundary.multiply boundary.zmmul boundary.landingPads
  have size := (site_geometry member).2.1
  rw [show Image.strictRISCV64Bytes.length = 440 by decide +kernel] at size
  have span := address_span (off:=site.offset) (n:=2) boundary.fetch.codeExtent size
  have inside : (textRegion base).Contains pc := by
    rw [atSite]
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] using span 0 (by decide)
  have within : base.toNat ≤ pc.toNat ∧ pc.toNat < base.toNat + 440 := inside
  unfold EStateM.run retireWithin
  rw [atPC]
  dsimp only
  rw [if_pos within,fetched]
  exact retire_site member pc next atPC exec atNext

def allocation (s : Machine) (base sp : Address) : Machine :=
  put (put (put s .nextPC (base + 2#64)) .x2 (sp - 112#64)) .PC (base + 2#64)

theorem allocate_stack {s : Machine} {place : Placement} {base sp : Address}
    (boundary : ExecutionBoundary place s base) (atPC : s.regs.get? .PC = some base)
    (stack : s.regs.get? .x2 = some sp) :
    (retireWithin base).run s = .ok true (allocation s base sp) := by
  let staged := put s .nextPC (base+2#64)
  have stagedStack : staged.regs.get? .x2 = some sp :=
    (read_put_other _ _ _ _ (by decide)).trans stack
  have readSP : (rX_bits (.Regidx 2#5)).run staged = .ok sp staged := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read staged .x2 sp stagedStack]
  have exec : (executeScalar (siteAt 0).scalar).run staged =
      .ok (.Retire_Success ()) (put staged .x2 (sp-112#64)) := by
    change (execute_ITYPE (-112) (.Regidx 2) (.Regidx 2) .ADDI).run staged = _
    apply add_immediate _ _ _ _ readSP
    change (wX_bits (.Regidx 2) (sp + (-112#64))).run staged = _
    rw [← BitVec.sub_eq_add_neg]
    rfl
  have target : (put staged .x2 (sp-112#64)).regs.get? .nextPC = some (base+2#64) :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  exact retire_fetched (site_mem 0) boundary (BitVec.add_zero _).symm atPC exec target

theorem spill_opcode (i : Nat) (small : i < 13) :
    ∀ j : Fin 144, j.val = i + 1 →
      (siteAt j).offset = 2+2 * i ∧ (siteAt j).encoding.width = 2 ∧
      (siteAt j).scalar = .STORE (BitVec.ofNat 12 (8 * i),.Regidx (saveIndex i),.Regidx 2,8) := by
  intro j index
  have same : j = (⟨i+1,by omega⟩ : Fin 144) := Fin.ext index
  rw [same]
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
      i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨rfl,rfl,rfl⟩

theorem spill_slot {place : Placement} {s : Machine} {base sp value physical : Address}
    (i : Nat) (small : i < 13) (boundary : ExecutionBoundary place s base)
    (atPC : s.regs.get? .PC = some (base + BitVec.ofNat 64 (2+2 * i)))
    (stack : s.regs.get? .x2 = some sp)
    (aligned : (sp + BitVec.ofNat 64 (8 * i)).toNat % 8 = 0)
    (ram : OrdinaryWordWrite (put s .nextPC (base + BitVec.ofNat 64 (4+2 * i)))
      (sp + BitVec.ofNat 64 (8 * i)) physical)
    (readSaved : (rX_bits (.Regidx (saveIndex i))).run (put s .nextPC (base+BitVec.ofNat 64 (4+2 * i))) =
      .ok value (put s .nextPC (base+BitVec.ofNat 64 (4+2 * i)))) :
    let next := base + BitVec.ofNat 64 (4+2 * i)
    (retireWithin base).run s = .ok true (put (patchWord (put s .nextPC next) physical value) .PC next) := by
  let site := siteAt ⟨i+1,by omega⟩
  obtain ⟨offset,width,instr⟩ := spill_opcode i small ⟨i+1,by omega⟩ rfl
  let next := base + BitVec.ofNat 64 (4+2 * i)
  let staged := put s .nextPC next
  have ipEq : base + BitVec.ofNat 64 (2+2 * i) = base + BitVec.ofNat 64 site.offset := by
    change _ = base + BitVec.ofNat 64 (siteAt ⟨i+1,by omega⟩).offset
    rw [offset]
  have nextEq : base + BitVec.ofNat 64 (2+2 * i) + BitVec.ofNat 64 site.encoding.width = next := by
    change _ + BitVec.ofNat 64 (siteAt ⟨i+1,by omega⟩).encoding.width = _
    rw [width,BitVec.add_assoc,← BitVec.ofNat_add]
    congr 2
    omega
  have stagedStack : staged.regs.get? .x2 = some sp :=
    (read_put_other _ _ _ _ (by decide)).trans stack
  have imm : sign_extend (m:=64) (BitVec.ofNat 12 (8 * i)) = BitVec.ofNat 64 (8 * i) := by
    have finite : ∀ j : Fin 13,
        sign_extend (m:=64) (BitVec.ofNat 12 (8 * j.val)) = BitVec.ofNat 64 (8 * j.val) := by decide +kernel
    exact finite ⟨i,small⟩
  have exec' := run_store_word (.Regidx (saveIndex i)) (BitVec.ofNat 12 (8 * i)) ram aligned
    stagedStack (congrArg (sp+·) imm) readSaved
  have exec : (executeScalar site.scalar).run (put s .nextPC
      (base + BitVec.ofNat 64 (2+2 * i) + BitVec.ofNat 64 site.encoding.width)) =
      .ok (.Retire_Success ()) (patchWord staged physical value) := by
    rw [nextEq]
    change (executeScalar (siteAt ⟨i+1,by omega⟩).scalar).run staged = _
    rw [instr]
    exact exec'
  have target : (patchWord staged physical value).regs.get? .nextPC = some next := by
    rw [Discv5.Bucket.RISCV64.word_regs]
    exact read_put _ _ _
  exact retire_fetched (site_mem ⟨i+1,by omega⟩) boundary ipEq atPC exec target

private def stackPlacement (p : Placement) : Discv5.Bucket.RISCV64.Placement :=
  ⟨p.physical,p.executable,p.readable,p.writable,p.ordinary⟩

def spilled (p : Placement) (s : Machine) (base : Address) (n : Nat) : Machine :=
  Discv5.Bucket.RISCV64.pushState (stackPlacement p) s base n

open Discv5.Bucket.RISCV64 (stack stackPointer savedGpr snapshot slotAddress slotPC)

inductive RunsFor (base : Address) : Nat → Machine → Machine → Prop where
  | done (s : Machine) : RunsFor base 0 s s
  | snoc {a b c : Machine} {n : Nat} : RunsFor base n a b → (retireWithin base).run b = .ok true c → RunsFor base (n+1) a c

theorem RunsFor.trans {base : Address} {a b c : Machine} {m n : Nat} (first : RunsFor base m a b)
    (second : RunsFor base n b c) : RunsFor base (m+n) a c := by
  induction second with
  | done => exact first
  | snoc partialRun step ih => exact .snoc (ih first) step

/-- Stable input and execute permissions for the fixed 14-instruction prologue.
The ordinary-RAM stack grants apply at the PC-staged states used by the ISA. -/
structure PrologueGrant (place : Placement) (s : Machine) (base : Address) : Prop where
  initial : ExecutionBoundary place s base
  atPC : s.regs.get? .PC = some base
  stackReg : s.regs.get? .x2 = some (stackPointer s)
  saved : ∀ i < 13, (savedGpr s i).isSome
  executableSlots : ∀ i < 13, ExecutionBoundary place (spilled place s base i) base
  alignedSlots : ∀ i < 13, (slotAddress s i).toNat % 8 = 0
  stackSlots : ∀ i < 13,
    OrdinaryWordWrite (put (spilled place s base i) .nextPC (slotPC base (i+1)))
      (slotAddress s i) (place.physical (slotAddress s i))

private theorem current_saved (p : Placement) (s : Machine) (base : Address)
    (i : Nat) (small : i < 13) :
    (rX_bits (.Regidx (saveIndex i))).run (put (spilled p s base i) .nextPC (slotPC base (i+1))) =
      .ok (snapshot s i) (put (spilled p s base i) .nextPC (slotPC base (i+1))) ∨
    savedGpr s i = none := by
  let t := put (spilled p s base i) .nextPC (slotPC base (i+1))
  have same : savedGpr t i = savedGpr s i := by
    dsimp only [t,spilled]
    rw [Discv5.Bucket.RISCV64.saved_put .nextPC _ _ (.inr (.inl rfl)),
      Discv5.Bucket.RISCV64.saved_values_equal]
  cases hr : savedGpr s i with
  | none => exact .inr rfl
  | some value =>
    apply Or.inl
    have same' := same.trans hr
    have valueEq : snapshot s i = value := by simp [snapshot,hr]
    rw [valueEq]
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
        i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [savedGpr] at same' <;>
      simp [saveIndex,rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg]
    · exact run_read t .x1 value same'
    · exact run_read t .x8 value same'
    · exact run_read t .x9 value same'
    · exact run_read t .x18 value same'
    · exact run_read t .x19 value same'
    · exact run_read t .x20 value same'
    · exact run_read t .x21 value same'
    · exact run_read t .x22 value same'
    · exact run_read t .x23 value same'
    · exact run_read t .x24 value same'
    · exact run_read t .x25 value same'
    · exact run_read t .x26 value same'
    · exact run_read t .x27 value same'

theorem prologue_prefix {p : Placement} {s : Machine} {base : Address} (entry : PrologueGrant p s base)
    (n : Nat) (bound : n ≤ 13) : RunsFor base (n+1) s (spilled p s base n) := by
  induction n with
  | zero => exact .snoc (.done s) (allocate_stack entry.initial entry.atPC entry.stackReg)
  | succ n ih =>
    have small : n < 13 := by omega
    have executable := entry.executableSlots n small
    have pc := Discv5.Bucket.RISCV64.push_pc (stackPlacement p) s base n
    have stack := Discv5.Bucket.RISCV64.push_sp (stackPlacement p) s base n
    have source := (current_saved p s base n small).resolve_right (by
      intro none
      have present := entry.saved n small
      simp [none] at present)
    have following : slotPC base (n+1) = base + BitVec.ofNat 64 (4 + 2 * n) := by
      unfold slotPC
      congr 2
      omega
    have grant := entry.stackSlots n small
    rw [following] at grant source
    have step := spill_slot n small executable pc stack (entry.alignedSlots n small) grant source
    have exactStep : (retireWithin base).run (spilled p s base n) = .ok true (spilled p s base (n+1)) := by
      simpa only [spilled,Discv5.Bucket.RISCV64.pushState, following, stackPlacement] using step
    exact .snoc (ih (by omega)) exactStep

theorem prologue {p : Placement} {s : Machine} {base : Address} (entry : PrologueGrant p s base) :
    RunsFor base 14 s (spilled p s base 13) :=
  prologue_prefix entry 13 (by decide)

end Discv5.ENRTextDecode.RISCV64
