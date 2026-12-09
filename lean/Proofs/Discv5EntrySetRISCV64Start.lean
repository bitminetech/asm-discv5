import Proofs.Discv5EntrySetRISCV64Scalar

namespace Discv5.EntrySet.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement word_regs view)

set_option maxRecDepth 4096
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

private theorem pushed_input (p : Placement) (s : Machine) (base : Address) (n : Nat)
    (r : Register) (pc : r ≠ .PC) (next : r ≠ .nextPC) (sp : r ≠ .x2) :
    (pushState p s base n).regs.get? r = s.regs.get? r := by
  induction n with
  | zero =>
    unfold pushState Discv5.Bucket.RISCV64.pushState Discv5.Bucket.RISCV64.allocation
    simp only [read_put_other _ _ _ _ pc,read_put_other _ _ _ _ next,read_put_other _ _ _ _ sp]
  | succ n ih =>
    simp only [pushState,Discv5.Bucket.RISCV64.pushState,read_put_other _ _ _ _ pc,
      word_regs,read_put_other _ _ _ _ next]
    exact ih

theorem setup_arguments {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    ∃ trace t, Replay base (link s) s trace t ∧ Cursor p s base 19 t ∧
      t.regs.get? .x9 = some (stateAddress s) ∧ t.regs.get? .x18 = some (keyLoan s).base ∧
      t.regs.get? .x19 = some (BitVec.ofNat 64 (keyLoan s).size) ∧
      t.regs.get? .x20 = some (valueLoan s).base ∧
      t.regs.get? .x21 = some (BitVec.ofNat 64 (valueLoan s).size) ∧
      t.mem = (spillMemory p s 13).mem ∧
      (∀ a, Readable s a → ¬(stack s).Contains a → (view p t).byteAt a = (view p s).byteAt a) := by
  obtain ⟨trace,start⟩ := spills entry 13 (by decide)
  let u := pushState p s base 13
  have c : Cursor p s base 14 u :=
    ⟨prologue_frame entry 13 (by decide),Discv5.Bucket.RISCV64.push_pc p s base 13,
      Discv5.Bucket.RISCV64.push_sp p s base 13⟩
  have reg10 : u.regs.get? .x10 = some (stateAddress s) :=
    (pushed_input p s base 13 .x10 (by decide) (by decide) (by decide)).trans entry.stateReg
  have reg11 : u.regs.get? .x11 = some (keyLoan s).base :=
    (pushed_input p s base 13 .x11 (by decide) (by decide) (by decide)).trans entry.keyReg
  have reg12 : u.regs.get? .x12 = some (BitVec.ofNat 64 (keyLoan s).size) :=
    (pushed_input p s base 13 .x12 (by decide) (by decide) (by decide)).trans entry.keyLengthReg
  have reg13 : u.regs.get? .x13 = some (valueLoan s).base :=
    (pushed_input p s base 13 .x13 (by decide) (by decide) (by decide)).trans entry.valueReg
  have reg14 : u.regs.get? .x14 = some (BitVec.ofNat 64 (valueLoan s).size) :=
    (pushed_input p s base 13 .x14 (by decide) (by decide) (by decide)).trans entry.valueLengthReg
  obtain ⟨a,ca⟩ := c.moveAt (j := (15 : SiteIndex)) entry .x9 .x10 (stateAddress s)
    (by simpa [prepared,Gpr.read,read_put_other] using reg10) rfl rfl
  obtain ⟨b,cb⟩ := ca.moveAt (j := (16 : SiteIndex)) entry .x18 .x11 (keyLoan s).base
    (by simpa [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other] using reg11) rfl rfl
  obtain ⟨d,cd⟩ := cb.moveAt (j := (17 : SiteIndex)) entry .x19 .x12 (BitVec.ofNat 64 (keyLoan s).size)
    (by simpa [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other] using reg12) rfl rfl
  obtain ⟨e,ce⟩ := cd.moveAt (j := (18 : SiteIndex)) entry .x20 .x13 (valueLoan s).base
    (by simpa [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other] using reg13) rfl rfl
  obtain ⟨f,cf⟩ := ce.moveAt (j := (19 : SiteIndex)) entry .x21 .x14 (BitVec.ofNat 64 (valueLoan s).size)
    (by simpa [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other] using reg14) rfl rfl
  refine ⟨_,_,((((start.append a).append b).append d).append e).append f,cf,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals try simp [prepared,writeAdvance,Gpr.read,Gpr.write,read_put_other,read_put]
  all_goals try exact Discv5.Bucket.RISCV64.push_mem p s base 13
  intro a readable away
  exact push_preserves_readable entry readable away 13 (by decide)

end Discv5.EntrySet.RISCV64
