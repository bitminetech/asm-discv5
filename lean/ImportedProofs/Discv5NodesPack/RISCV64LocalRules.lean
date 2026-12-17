import ImportedProofs.Discv5NodesPack.RISCV64Audit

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

theorem boot (o : Start p base l I R flag code initial) :
    Total (Step base c initial) (Audit base c initial) (.localOps .enter) initial
      (Inv p base l code initial flag (.head 0 R I)) :=
  local_step o.run (o.save.data o.space o.data.valid) o.enter

theorem begin_rule (w : Here p base l code initial flag r i r.lo (num n) 20 s)
    (g : ∀ t, Kept s t → t.mem = s.mem → Ready p t base (link initial)) : Total (Step base c initial) (Audit base c initial) (.localOps .beginGroup) s
      (Inv p base l code initial flag (.scan n r i 0)) := by
  obtain ⟨path,next,same⟩ := Here.begin_step w g
  exact local_step path same next

theorem at_end (w : Group p base l code initial flag r i (width r) n 22 s)
    (g : ∀ t, Kept s t → t.mem = s.mem → Ready p t base (link initial)) (empty : (rest r).records = []) :
    Total (Step base c initial) (Audit base c initial) (.localOps .atEnd) s
      (Inv p base l code initial flag (.count n r i)) := by
  obtain ⟨path,next⟩ := Group.select w g
  have site : loopTarget (ix r (width r)) r.hi = 37 := by
    rw [ended empty,loopTarget,if_pos (Nat.le_refl _)]
  rw [site] at next
  exact local_step path (fun _ _ => rfl) next

theorem count_rule (w : Group p base l code initial flag r i (width r) n 37 s)
    (g : ∀ t, Kept s t → t.mem = s.mem → Ready p t base (link initial)) (on : flag ≠ 0#64) :
    Total (Step base c initial) (Audit base c initial) (.localOps .count) s
      (Inv p base l code initial flag (.send n r i)) := by
  obtain ⟨path,next⟩ := Group.count w g
  rw [dispatchTarget,if_neg on] at next
  exact local_step path (fun _ _ => rfl) next

theorem skip_rule (w : Group p base l code initial flag r i (width r) n 37 s)
    (g : ∀ t, Kept s t → t.mem = s.mem → Ready p t base (link initial)) (off : flag = 0#64) :
    Total (Step base c initial) (Audit base c initial) (.localOps .count) s
      (Inv p base l code initial flag (.repeat n r i)) := by
  obtain ⟨path,next⟩ := Group.count w g
  rw [dispatchTarget,if_pos off] at next
  exact local_step path (fun _ _ => rfl) next.here

theorem again_rule (w : Here p base l code initial flag r i (ix r (width r)) (num (n+1)) 45 s)
    (g : ∀ t, Kept s t → t.mem = s.mem → Ready p t base (link initial)) (more : (rest r).records ≠ []) :
    Total (Step base c initial) (Audit base c initial) (.localOps .repeat) s
      (Inv p base l code initial flag (.head (n+1) (rest r) i)) := by
  obtain ⟨path,next⟩ := Here.repeat w g
  rw [repeatTarget,if_pos (again w.mem.inputs.data.ready more)] at next
  exact local_step path (fun _ _ => rfl) next.rest

theorem leave_rule (w : Here p base l code initial flag r i (ix r (width r)) (num (n+1)) 45 s)
    (g : ∀ t, Kept s t → t.mem = s.mem → Ready p t base (link initial)) (empty : (rest r).records = []) :
    Total (Step base c initial) (Audit base c initial) (.localOps .repeat) s
      (Inv p base l code initial flag (.leave (n+1) r i)) := by
  obtain ⟨path,next⟩ := Here.repeat w g
  have site : repeatTarget (ix r (width r)) r.hi = 46 := by
    rw [ended empty,repeatTarget,if_neg (Nat.lt_irrefl _)]
  rw [site] at next
  exact local_step path (fun _ _ => rfl) next

end Discv5.NodesPack.RISCV64
