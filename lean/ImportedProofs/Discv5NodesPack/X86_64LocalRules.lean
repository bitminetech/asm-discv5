import ImportedProofs.Discv5NodesPack.X86_64Audit

namespace Discv5.NodesPack.X86_64
open SendMessage (Layout Input Word)
open NodesSend (Request Record)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {flag : Word} {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}


open PacketEncode.X86_64 (fixedRegs)

variable {n k : Nat} {j : Site} {R : Request} {I : Input}
variable {auth : MsgFinish.X86_64.Authority}
variable {c : Driver l code R I}

theorem boot (o : Start l I R flag code initial) :
    Total (Step c initial) (Audit auth c initial) (.localOps .enter) initial
      (Inv l code initial flag (.head 0 R I)) :=
  local_step o.run (o.save.data o.space o.data.valid) o.enter

theorem begin_rule (o : Start l I R flag code initial) (w : Here l code initial flag r i r.lo (num n) 13 s)
     : Total (Step c initial) (Audit auth c initial) (.localOps .beginGroup) s
      (Inv l code initial flag (.scan n r i 0)) := by
  obtain ⟨path,next,same⟩ := Here.begin_step o w
  rw [w.regs.sp] at path
  exact local_step path same next

theorem at_end (o : Start l I R flag code initial) (w : Group l code initial flag r i (width r) n 15 s)
     (empty : (rest r).records = []) :
    Total (Step c initial) (Audit auth c initial) (.localOps .atEnd) s
      (Inv l code initial flag (.count n r i)) := by
  obtain ⟨path,next⟩ := Group.select o w
  have site : loopTarget (ix r (width r)) r.hi = 26 := by
    rw [ended empty,loopTarget,if_pos (Nat.le_refl _)]
  rw [site] at next
  exact local_step path (fun _ _ => rfl) next

theorem count_rule (o : Start l I R flag code initial) (w : Group l code initial flag r i (width r) n 26 s)
     (on : flag ≠ 0#64) :
    Total (Step c initial) (Audit auth c initial) (.localOps .count) s
      (Inv l code initial flag (.send n r i)) := by
  obtain ⟨path,next⟩ := Group.count o w
  rw [dispatchTarget,if_neg on] at next
  exact local_step path (fun _ _ => rfl) next

theorem skip_rule (o : Start l I R flag code initial) (w : Group l code initial flag r i (width r) n 26 s)
     (off : flag = 0#64) :
    Total (Step c initial) (Audit auth c initial) (.localOps .count) s
      (Inv l code initial flag (.repeat n r i)) := by
  obtain ⟨path,next⟩ := Group.count o w
  rw [dispatchTarget,if_pos off] at next
  exact local_step path (fun _ _ => rfl) next.here

theorem again_rule (o : Start l I R flag code initial) (w : Here l code initial flag r i (ix r (width r)) (num (n+1)) 35 s)
     (more : (rest r).records ≠ []) :
    Total (Step c initial) (Audit auth c initial) (.localOps .repeat) s
      (Inv l code initial flag (.head (n+1) (rest r) i)) := by
  obtain ⟨path,next⟩ := Here.repeat o w
  rw [repeatTarget,if_pos (again w.mem.inputs.data.ready more)] at next
  exact local_step path (fun _ _ => rfl) next.rest

theorem leave_rule (o : Start l I R flag code initial) (w : Here l code initial flag r i (ix r (width r)) (num (n+1)) 35 s)
     (empty : (rest r).records = []) :
    Total (Step c initial) (Audit auth c initial) (.localOps .repeat) s
      (Inv l code initial flag (.leave (n+1) r i)) := by
  obtain ⟨path,next⟩ := Here.repeat o w
  have site : repeatTarget (ix r (width r)) r.hi = 37 := by
    rw [ended empty,repeatTarget,if_neg (Nat.lt_irrefl _)]
  rw [site] at next
  exact local_step path (fun _ _ => rfl) next

end Discv5.NodesPack.X86_64
