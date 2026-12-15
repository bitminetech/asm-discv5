import Proofs.Discv5ShellReceiveMacOSX86Retirement

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellClose.X86_64.MacOS (decode)

set_option maxRecDepth 8192
set_option maxHeartbeats 6500000

variable {base stop : Val} {i : Image (UInt8)} {s t u : Cpu} {xs ys : List Access}

/-- Raw execution up to the next native operation, verified child or return. -/
def LinkedStep (base stop : Val) (s : Cpu) (o : Access) (t : Cpu) :=
  WrapperStep base stop s o t ∨ ∃ i ∈ intelImages, ImportStep base i s o t

def ExternalPC (base p : Val) :=
  (∀ j : Slot, p ≠ pcAt base j) ∧
    ∀ i ∈ intelImages, ∀ item ∈ importCode i, p ≠ rebaseAddress base item.1

abbrev LinkedRun (base stop : Val) := Retired (LinkedStep base stop)

theorem ExternalPC.outside (h : ExternalPC base s.rip) :
    Retired.Outside (LinkedStep base stop) s := by
  rintro _ _ (⟨j,_,_,pc,_⟩ | ⟨i,m,_,_,_,item,_,pc,_⟩)
  · exact h.1 j pc
  · exact h.2 i m _ item pc

theorem Segment.block (run : Segment base stop s xs t) : LinkedRun base stop s xs t := by
  have path := run.retired
  clear run
  induction path with
  | done => exact .done _
  | next h _ ih => exact .next (.inl h) ih

theorem ImportedExec.block (run : ImportedExec base i s xs t)
    (m : i ∈ intelImages) : LinkedRun base stop s xs t := by
  have path := run.retired
  clear run
  induction path with
  | done => exact .done _
  | next h _ ih => exact .next (.inr ⟨i,m,h⟩) ih

private theorem separated {a : Val} {bytes : List UInt8} {ins : Instr} {j : Slot}
    (m : i ∈ intelImages) (site : (a,bytes,ins) ∈ importCode i) :
    pcAt base j ≠ rebaseAddress base a := by
  have bound : ∀ slot : Slot, (BitVec.ofNat 64 (offset slot)).toNat < 942 := by decide +kernel
  have table : intelImages.all (fun img => (importCode img).all (fun item =>
      decide (942 ≤ (item.1 - intelLinkBase).toNat))) = true := by decide +kernel
  have lower : 942 ≤ (a - intelLinkBase).toNat := of_decide_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp table _ m) _ site)
  intro eq
  rw [pcAt,rebaseAddress,BitVec.add_right_inj] at eq
  rw [← eq] at lower
  exact Nat.not_le_of_gt (bound j) lower

private theorem disjoint_step {x y : Access} (m : i ∈ intelImages)
    (left : WrapperStep base stop s x t) (right : ImportStep base i s y u) : False := by
  obtain ⟨_,_,_,p,_⟩ := left
  obtain ⟨_,_,_,site,_,q,_⟩ := right
  exact separated m site (p.symm.trans q)

private theorem all_imports : intelImages.all (fun i => (importCode i).all (fun a =>
    intelImages.all (fun j => (importCode j).all (fun b =>
      decide (a.1 = b.1 → a.2.2.len = b.2.2.len))))) = true := by decide +kernel

theorem linked_unique : Retired.Unique (LinkedStep base stop) := by
  rintro _ _ _ _ _ (wrap | ⟨i,mi,left⟩) (wrap' | ⟨j,mj,right⟩)
  · exact wrapper_unique wrap wrap'
  · exact (disjoint_step mj wrap right).elim
  · exact (disjoint_step mi wrap' left).elim
  obtain ⟨_,_,_,a,_,pc,fa,da,rfl,rfl⟩ := left
  obtain ⟨_,_,_,b,_,pc',fb,db,rfl,rfl⟩ := right
  have address := pc.symm.trans pc'
  simp only [rebaseAddress,BitVec.add_right_inj,BitVec.sub_eq_add_neg,BitVec.add_left_inj] at address
  have len := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp all_imports _ mi) _ a) _ mj) _ b) address
  dsimp only at len
  rw [len] at fa
  cases fa.symm.trans fb
  cases Option.some.inj (da.symm.trans db)
  exact ⟨rfl,rfl⟩

theorem LinkedRun.unique (a : LinkedRun base stop s xs t) (b : LinkedRun base stop s ys u)
    (x : ExternalPC base t.rip) (y : ExternalPC base u.rip) : xs = ys ∧ t = u :=
  Retired.unique (step := LinkedStep base stop) linked_unique a b x.outside y.outside

theorem LinkedRun.bounded (part : LinkedRun base stop s xs t) (full : LinkedRun base stop s ys u)
    (last : ExternalPC base u.rip) :
    xs.length ≤ ys.length ∧ ∃ tail, ys = xs ++ tail ∧ LinkedRun base stop t tail u :=
  Retired.bounded (step := LinkedStep base stop) linked_unique part full last.outside

end Discv5.ShellReceive.MacOS.X86_64
