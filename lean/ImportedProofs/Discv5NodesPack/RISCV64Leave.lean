import ImportedProofs.Discv5NodesPack.RISCV64LocalRules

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
variable {c : Driver p l code R I}

theorem finish_rule (o : Start p base l I R flag code initial) (w : Here p base l code initial flag r i (ix r (width r)) (num n) 46 s)
    (g : ∀ t, Kept s t → t.mem = s.mem → Ready p t base (link initial))
    (mapped : ExitPlatform p initial (result base (num n) s) base) :
    Total (Step base c initial) (Audit base c initial) (.localOps .finish) s
      (Inv p base l code initial flag (.done n)) := by
  have h := w.regs
  have path := result_run g w.pc h.packets
  let t := (result base (num n) s)
  have sp : t.regs.get? .x2 = some (level l) :=
    (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans h.sp
  have fixed : fixedRegs t = fixedRegs s :=
    Prod.ext (advance_other _ _ _ _ _ (by decide) (by decide) (by decide))
      (advance_other _ _ _ _ _ (by decide) (by decide) (by decide))
  have exit : Epilogue base l initial t :=
    ⟨path.2.2,sp,fixed.trans h.fixed⟩
  have value : t.regs.get? .x10 = some (num n) :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  obtain ⟨v,tail,mem,abi,ret⟩ := leave o exit w.mem.saved mapped
  have same : (ramView p v) = (ramView p s) := by
    unfold ramView view; simp only [mem]; rfl
  refine local_step (path.1.append tail) ?_ (show Result p base l code initial n v from ?_)
  · rw [same]
    exact fun _ _ => rfl
  · refine ⟨abi,ret.trans value,?_,r,i,?_⟩
    · rw [same]
      exact w.mem.text
    · rw [same]
      exact w.mem.inputs

end Discv5.NodesPack.RISCV64
