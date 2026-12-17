import ImportedProofs.Discv5NodesPack.ARM64Audit

namespace Discv5.NodesPack.ARM64
open SendMessage (Layout Input Word)
open NodesSend (Request Record)
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {flag : Word} {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : State}


open PacketEncode.ARM64 (fixedRegs)

variable {n k : Nat} {j : Site} {R : Request} {I : Input}
variable {c : Driver l code R I}

theorem boot (o : Start l I R flag code initial) :
    Total (Step c initial) (Audit c initial) (.localOps .enter) initial
      (Inv l code initial flag (.head 0 R I)) :=
  local_step o.run (o.save.data o.space o.data.valid) o.enter

theorem begin_rule (o : Start l I R flag code initial) (w : Here l code initial flag r i r.lo (num n) 13 s)
    (g : ∀ t : Site, s.mem.canExec (sitePC initial.pc t) 4 = true) : Total (Step c initial) (Audit c initial) (.localOps .beginGroup) s
      (Inv l code initial flag (.scan n r i 0)) := by
  obtain ⟨path,next,same⟩ := Here.begin_step o w g
  exact local_step path same next

theorem at_end (o : Start l I R flag code initial) (w : Group l code initial flag r i (width r) n 15 s)
    (g : ∀ t : Site, s.mem.canExec (sitePC initial.pc t) 4 = true) (empty : (rest r).records = []) :
    Total (Step c initial) (Audit c initial) (.localOps .atEnd) s
      (Inv l code initial flag (.count n r i)) := by
  obtain ⟨path,next⟩ := Group.select o w g
  have site : loopTarget (ix r (width r)) r.hi = 28 := by
    rw [ended empty,loopTarget,if_pos (Nat.le_refl _)]
  rw [site] at next
  exact local_step path (fun _ _ => rfl) next

theorem count_rule (o : Start l I R flag code initial) (w : Group l code initial flag r i (width r) n 28 s)
    (g : ∀ t : Site, s.mem.canExec (sitePC initial.pc t) 4 = true) (on : flag ≠ 0#64) :
    Total (Step c initial) (Audit c initial) (.localOps .count) s
      (Inv l code initial flag (.send n r i)) := by
  obtain ⟨path,next⟩ := Group.count o w g
  rw [dispatchTarget,if_neg on] at next
  exact local_step path (fun _ _ => rfl) next

theorem skip_rule (o : Start l I R flag code initial) (w : Group l code initial flag r i (width r) n 28 s)
    (g : ∀ t : Site, s.mem.canExec (sitePC initial.pc t) 4 = true) (off : flag = 0#64) :
    Total (Step c initial) (Audit c initial) (.localOps .count) s
      (Inv l code initial flag (.repeat n r i)) := by
  obtain ⟨path,next⟩ := Group.count o w g
  rw [dispatchTarget,if_pos off] at next
  exact local_step path (fun _ _ => rfl) next.here

theorem again_rule (o : Start l I R flag code initial) (w : Here l code initial flag r i (ix r (width r)) (num (n+1)) 36 s)
    (g : ∀ t : Site, s.mem.canExec (sitePC initial.pc t) 4 = true) (more : (rest r).records ≠ []) :
    Total (Step c initial) (Audit c initial) (.localOps .repeat) s
      (Inv l code initial flag (.head (n+1) (rest r) i)) := by
  obtain ⟨path,next⟩ := Here.repeat o w g
  rw [repeatTarget,if_pos (again w.mem.inputs.data.ready more)] at next
  exact local_step path (fun _ _ => rfl) next.rest

theorem leave_rule (o : Start l I R flag code initial) (w : Here l code initial flag r i (ix r (width r)) (num (n+1)) 36 s)
    (g : ∀ t : Site, s.mem.canExec (sitePC initial.pc t) 4 = true) (empty : (rest r).records = []) :
    Total (Step c initial) (Audit c initial) (.localOps .repeat) s
      (Inv l code initial flag (.leave (n+1) r i)) := by
  obtain ⟨path,next⟩ := Here.repeat o w g
  have site : repeatTarget (ix r (width r)) r.hi = 38 := by
    rw [ended empty,repeatTarget,if_neg (Nat.lt_irrefl _)]
  rw [site] at next
  exact local_step path (fun _ _ => rfl) next

end Discv5.NodesPack.ARM64
