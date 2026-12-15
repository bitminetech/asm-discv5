import Proofs.Discv5ShellReceiveMacOSX86LinkedStep

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.ShellReceive.MacOS.Imports

set_option maxRecDepth 6500
set_option maxHeartbeats 3000000

variable {base stop a : Val} {s t u : Cpu} {o : Access} {tr : List Access}

def Independent (a : Val) (e : Access) :=
  (∀ i < e.width, e.pc + BitVec.ofNat 64 i ≠ a) ∧ ReadOutside a e ∧ WriteOutside a e

theorem LinkedStep.commute (run : LinkedStep base stop s o t) (b : BitVec 8)
    (safe : Independent a o) : LinkedStep base stop (patch s a b) o (patch t a b) := by
  rcases run with ⟨i,live,away,pc,decoded,rfl,rfl⟩ |
      ⟨i,mem,addr,bytes,ins,site,live,pc,loaded,dec,rfl,rfl⟩
  · obtain ⟨code,rd,wr⟩ := safe
    obtain ⟨obs,effect⟩ := instruction_peer i s a b live rd wr
    obtain ⟨p,n⟩ := observe_geometry s (instruction i)
    rw [p,n] at code
    refine .inl ⟨i,live,away,pc,?_,obs.symm,effect⟩
    rw [patch_fetch s _ a b code]
    exact decoded
  · have table : intelImages.all (fun img => (importCode img).all
        (fun item => (localForm? item.2.2.op).isSome)) = true := by decide +kernel
    have recognized : (localForm? ins.op).isSome = true :=
      List.all_eq_true.mp (List.all_eq_true.mp table _ mem) _ site
    obtain ⟨⟨shape⟩,_⟩ := Option.isSome_iff_exists.mp recognized
    obtain ⟨code,rd,wr⟩ := safe
    obtain ⟨obs,effect⟩ := local_form_peer s ins a b shape live rd wr
    obtain ⟨p,n⟩ := observe_geometry s ins
    rw [p,n] at code
    exact .inr ⟨i,mem,addr,bytes,ins,site,live,pc,(patch_fetch s _ a b code).trans loaded,
      dec,obs.symm,effect.symm⟩

theorem LinkedRun.commute (run : LinkedRun base stop s tr t) (b : BitVec 8)
    (safe : ∀ item ∈ tr, Independent a item) :
    LinkedRun base stop (patch s a b) tr (patch t a b) := by
  induction run with
  | done => exact .done _
  | next first _ ih =>
    exact .next (first.commute b (safe _ (List.mem_cons_self ..)))
      (ih fun _ h => safe _ (List.mem_cons_of_mem _ h))

theorem LinkedRun.prefix_commutes (run : LinkedRun base stop s tr t) (b : BitVec 8)
    (safe : ∀ item ∈ tr, Independent a item) (n : Nat) :
    ∃ mid, LinkedRun base stop s (tr.take n) mid ∧
      LinkedRun base stop (patch s a b) (tr.take n) (patch mid a b) ∧
      LinkedRun base stop (patch mid a b) (tr.drop n) (patch t a b) := by
  obtain ⟨mid,front,tail⟩ := run.cut n
  exact ⟨mid,front,LinkedRun.commute front b (fun _ h => safe _ (List.mem_of_mem_take h)),
    LinkedRun.commute tail b (fun _ h => safe _ (List.mem_of_mem_drop h))⟩

end Discv5.ShellReceive.MacOS.X86_64
