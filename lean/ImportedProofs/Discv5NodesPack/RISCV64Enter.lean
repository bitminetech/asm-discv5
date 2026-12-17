import ImportedProofs.Discv5NodesPack.RISCV64Inv

noncomputable section

namespace Discv5.NodesPack.RISCV64
open SendMessage (Layout Input Word)
open NodesSend (Request Record)
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {flag : Word} {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}


open PacketEncode.RISCV64 (fixedRegs)

variable {n k : Nat} {j : SiteIndex} {R : Request} {I : Input}

theorem first_reg (p : Placement) (base : Address) (initial : Machine) (l : Layout) (r : Request)
    (flag : Word) (j : Register) (pc : j ≠ .PC) (np : j ≠ .nextPC)
    (a : j ≠ .x26) (b : j ≠ .x9) (c : j ≠ .x18) (d : j ≠ .x19) (e : j ≠ .x20) (f : j ≠ .x21) :
    (first p base initial l r flag).regs.get? j = (pushState p initial base 13).regs.get? j := by
  unfold first init
  rw [advance_other _ _ _ _ _ pc f np,
      advance_other _ _ _ _ _ pc e np,
      advance_other _ _ _ _ _ pc d np,
      advance_other _ _ _ _ _ pc c np,
      advance_other _ _ _ _ _ pc b np,
      advance_other _ _ _ _ _ pc a np]

theorem Start.enter (o : Start p base l i r flag code initial) :
    Here p base l code initial flag r i r.lo (num 0) 20 (first p base initial l r flag) := by
  have inputs := o.data.transfer (o.save.data o.space o.data.valid)
  have saved : SameBytes (ramView p (pushState p initial base 13)) (ramView p (pushState p initial base 13)) (outer l) :=
    .refl _ o.space.valid
  have mem : Storage p base l code initial r i (first p base initial l r flag) :=
    ⟨inputs,o.save.text o.space,saved⟩
  have zero : r.lo = 0#64 := by rw [Request.lo,o.zero]
  have keep (j : Register) (a : j ≠ .PC) (b : j ≠ .nextPC) (c : j ≠ .x26) (d : j ≠ .x9)
      (e : j ≠ .x18) (f : j ≠ .x19) (g : j ≠ .x20) (h : j ≠ .x21) (sp : j ≠ .x2) :
      (first p base initial l r flag).regs.get? j = initial.regs.get? j :=
    (first_reg _ _ _ _ _ _ j a b c d e f g h).trans (push_preserves _ _ _ _ sp a b 13)
  refine ⟨read_put _ _ _,?_,mem⟩
  refine ⟨?_,?_,?_,?_,?_,?_,Prod.ext (keep .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) (keep .x4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)),?_,?_⟩
  · unfold first init
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide),
      advance_other _ _ _ _ _ (by decide) (by decide) (by decide),
      advance_other _ _ _ _ _ (by decide) (by decide) (by decide),
      advance_other _ _ _ _ _ (by decide) (by decide) (by decide),
      advance_other _ _ _ _ _ (by decide) (by decide) (by decide),
      advanceData,read_put_other _ _ _ _ (by decide),read_put]
  · rw [zero]
    unfold first init
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide),
      advanceData,read_put_other _ _ _ _ (by decide),read_put]
    rfl
  · unfold first init
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide),
      advance_other _ _ _ _ _ (by decide) (by decide) (by decide),
      advance_other _ _ _ _ _ (by decide) (by decide) (by decide),
      advance_other _ _ _ _ _ (by decide) (by decide) (by decide),
      advanceData,read_put_other _ _ _ _ (by decide),read_put]
  · unfold first init
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide),
      advance_other _ _ _ _ _ (by decide) (by decide) (by decide),
      advance_other _ _ _ _ _ (by decide) (by decide) (by decide),
      advanceData,read_put_other _ _ _ _ (by decide),read_put]
  · unfold first init
    rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide),
      advance_other _ _ _ _ _ (by decide) (by decide) (by decide),
      advanceData,read_put_other _ _ _ _ (by decide),read_put]
  · unfold first init
    dsimp only
    rw [advanceData,read_put_other _ _ _ _ (by decide),read_put]

    rfl
  · rw [first_reg _ _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact (setup_cursor _ _ _).2.1.trans (congrArg some o.sp)
  · constructor
    · obtain ⟨v,h⟩ := o.entry.saved 1 (by decide)
      exact ⟨v,(keep .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h⟩
    · obtain ⟨v,h⟩ := o.entry.saved 9 (by decide)
      exact ⟨v,(keep .x24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h⟩
    · obtain ⟨v,h⟩ := o.entry.saved 10 (by decide)
      exact ⟨v,(keep .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h⟩
    · obtain ⟨v,h⟩ := o.entry.saved 12 (by decide)
      exact ⟨v,(keep .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h⟩

end Discv5.NodesPack.RISCV64
