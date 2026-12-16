import Proofs.Discv5NodesRecordARM64InsertWrites

namespace Discv5.NodesRecord.InsertARM64
open Arm64 Discv5.Baseline Discv5.CandidateInsert.ARM64
open Discv5.NodeAdd.ARM64 (supportedInstruction supported_ambient supported_x18 ambient)
open Discv5.Bucket.ARM64 (read32_agrees)

set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

private theorem event_pc (base : Address) (s : State) (i : Instr) :
    (observe base s i).pc = s.pc := by
  cases i <;> try rfl
  case str w rt mode =>
    cases w <;> simp only [observe,CandidateFind.ARM64.observe,Bucket.ARM64.observe] <;>
      split <;> rfl
  case ldr w sz signed rt mode => cases w <;> cases sz <;> cases signed <;> rfl
  case stp w _ _ _ => cases w <;> rfl
  case ldp w signed _ _ _ => cases w <;> cases signed <;> rfl

theorem platform_steps {initial s t : State} {events : List Access}
    (entry : Entry initial)
    (run : Replay initial.pc (returnPC initial) s events t)
    (granted : ∀ e ∈ events, Granted initial e)
    (stable : OutsideWrites initial s) :
    ambient t = ambient s ∧ t.readReg64 (.gpr 18) = s.readReg64 (.gpr 18) ∧
      ARM64.Reads s.mem t.mem := by
  induction run with
  | done => exact ⟨rfl,rfl,ARM64.Reads.refl _⟩
  | @next s t i tail _ _ fetched _ ih =>
    have valid := granted _ List.mem_cons_self
    have text (a : Address) (code : inCode initial a) : ¬ writableLoan initial a := by
      obtain ⟨r,mem,hit⟩ := code
      obtain ⟨stack,table⟩ := entry.writableSeparate r (List.mem_append_left _ mem)
      exact fun h => h.elim (stack a hit) (table a hit)
    have reads := valid.2.1
    rw [event_pc] at reads
    have same : s.mem.read32 s.pc = initial.mem.read32 s.pc :=
      read32_agrees (fun j hj => stable _ (text _ (reads j hj)))
    have hit : inCode initial s.pc := by
      simpa using reads 0 (by decide)
    have safe : permitted (storeSite initial.pc s.pc) i = true := by
      unfold Program.fetchMem at fetched
      split at fetched
      · contradiction
      split at fetched
      · contradiction
      · rename_i aligned
        simp [same] at fetched
        exact loaded_instruction entry hit (Decidable.byContradiction aligned) fetched.2
    have supported : supportedInstruction i = true := (Bool.and_eq_true_iff.mp safe).1
    have next : OutsideWrites initial ((program initial.pc).evalInst i s) := by
      intro a out
      refine (store_frame s initial.pc i a safe ?_).trans (stable a out)
      intro addr size write j hj eq
      exact out (eq ▸ (valid.2.2.2 addr size write).2 j hj)
    obtain ⟨machine,reg,read⟩ := ih (fun e h => granted e (List.mem_cons_of_mem _ h)) next
    exact ⟨machine.trans (supported_ambient initial.pc s i supported),
      reg.trans (supported_x18 initial.pc s i supported),(step_reads s initial.pc i safe).trans read⟩

theorem platform {s t : State} {events : List Access}
    (checked : Equal CandidateInsert.ARM64.requirements) (entry : Entry s) (done : Completed s t events) :
    NodeFind.ARM64.keptMachine t = NodeFind.ARM64.keptMachine s ∧
      t.readReg64 (.gpr 18) = s.readReg64 (.gpr 18) ∧
      ARM64.Reads s.mem t.mem := by
  obtain ⟨machine,x18,read⟩ := platform_steps entry done.1
    (checked.memorySafety s t events entry done).1 (fun _ _ => rfl)
  refine ⟨?_,x18,read⟩
  simpa [ambient,NodeFind.ARM64.keptMachine,entry.live,done.2.2] using machine

end Discv5.NodesRecord.InsertARM64
