import Proofs.Discv5ShellReceiveMacOSArm64LinkedStep

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr.ARM64 (Observation observe)
open Discv5.ShellReceive.MacOS.Imports

set_option maxRecDepth 6500
set_option maxHeartbeats 3000000

variable {base stop a : Address} {s t u : State} {o : Observation} {tr : List Observation}

private def admitted (ins : Instr) : Bool :=
  supportedKind ins || decide (ins = .ldrLit .W32 false (.gpr 16) 8)

private theorem import_admitted {i : Image (BitVec 32)} {addr : Address} {w : BitVec 32}
    {ins : Instr} (member : i ∈ armImages) (site : (addr,w) ∈ importSites i)
    (decoded : decode w = some ins) :
    supportedKind ins = true ∨ ins = .ldrLit .W32 false (.gpr 16) 8 := by
  have table : armImages.all (fun img => (importSites img).all
      (fun p => ((decode p.2).map admitted).getD false)) = true := by decide +kernel
  have check := List.all_eq_true.mp (List.all_eq_true.mp table _ member) _ site
  simpa only [decoded,Option.map_some,Option.getD_some,admitted,Bool.or_eq_true,
    decide_eq_true_eq] using check

theorem literal_peer (program : Program) (s : State) (a : Address) (b : BitVec 8)
    (free : Apart a (s.pc + 8) 4) :
    let ins := Instr.ldrLit .W32 false (.gpr 16) 8
    program.evalInst ins (patch s a b) = patch (program.evalInst ins s) a b := by
  have read := patch_readable s.mem a (s.pc + 8) b 4 free
  have word := patch_read32 s.mem a (s.pc + 8) b free
  change (patch s a b).mem.canRead (s.pc + 8) 4 = _ at read
  change (patch s a b).mem.read32 (s.pc + 8) = _ at word
  simp only [Program.evalInst,execInstWithSvc,execLdrLit,patch_pc,Memory.readSized,
    Bool.false_eq_true,if_false,MemWidth.bytes]
  rw [read,word]
  repeat' split <;> simp_all

theorem LinkedStep.commute (run : LinkedStep base stop s o t) (b : BitVec 8)
    (safe : Independent a o) : LinkedStep base stop (patch s a b) o (patch t a b) := by
  rcases run with ⟨ins,j,live,away,pc,dec,loaded,rfl,rfl⟩ |
      ⟨i,mem,addr,w,ins,site,live,pc,dec,loaded,rfl,rfl⟩
  · have code := safe.1
    rw [observe_pc] at code
    obtain ⟨effect,obs⟩ := linked_retirement_commutes (linkedProgram base) s a b
      (List.getElem_mem j.isLt) dec safe.2.1 safe.2.2
    exact .inl ⟨ins,j,live,away,pc,dec,(patch_fetch _ s a b code).trans loaded,
      obs.symm,effect.symm⟩
  · refine .inr ⟨i,mem,addr,w,ins,site,live,pc,dec,?_,?_⟩
    · have code := safe.1
      have eq : (importObserve ins s).pc = s.pc := by
        unfold importObserve
        split <;> first | rfl | exact observe_pc _ _
      rw [eq] at code
      exact (patch_fetch _ s a b code).trans loaded
    · rcases import_admitted mem site dec with regular | rfl
      · rw [ordinary_observation regular] at safe
        rw [ordinary_observation regular,ordinary_observation regular]
        exact ⟨(patch_observe s a b ins).symm,
          (supported_patch _ s a b ins regular safe.2.1 safe.2.2).symm⟩
      · exact ⟨rfl,(literal_peer _ s a b (safe.2.1 _ _ rfl)).symm⟩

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

def WriteOutside (address : Address) (o : Observation) :=
  ∀ p n, o.write = some (p,n) → Apart address p n

theorem LinkedStep.frame (run : LinkedStep base stop s o t) (away : WriteOutside a o) :
    t.mem.cells a = s.mem.cells a := by
  rcases run with ⟨ins,j,_,_,_,dec,_,rfl,rfl⟩ |
      ⟨i,m,_,_,ins,site,_,_,dec,_,rfl,rfl⟩
  · exact supported_memory_frame _ _ _ _ (linked_supported (List.getElem_mem j.isLt) dec) away
  · rcases import_admitted m site dec with regular | rfl
    · rw [ordinary_observation regular] at away
      exact supported_memory_frame _ _ _ _ regular away
    · simp only [Program.evalInst,execInstWithSvc,execLdrLit]
      simp only [Bool.false_eq_true,if_false,MemWidth.bytes]
      split <;> rfl

theorem LinkedRun.frame (run : LinkedRun base stop s tr t)
    (away : ∀ o ∈ tr, WriteOutside a o) : t.mem.cells a = s.mem.cells a := by
  induction run with
  | done => rfl
  | next step _ ih =>
    exact (ih fun e h => away e (List.mem_cons_of_mem _ h)).trans
      (step.frame (away _ (List.mem_cons_self ..)))

end Discv5.ShellReceive.MacOS.ARM64
