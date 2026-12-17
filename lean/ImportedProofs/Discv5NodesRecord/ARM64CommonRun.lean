import ImportedProofs.Discv5NodesRecord.ARM64CleanTrace

namespace Discv5.ENRDecode.ARM64.Architectural
open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked

set_option maxRecDepth 20000
set_option maxHeartbeats 2600000


open Discv5.Hash.ARM64 (ScheduledPath stationary)
variable {d : DecoderLayout}

/-- First-return uniqueness only uses fetch and retirement of the
    stationary environment. It applies to the normalized input as well. -/
theorem unique {prog : Program} {tick s a b xs ys} {link : BitVec 64}
    (left : ScheduledPath prog (stationary d.scope) tick s xs a)
    (right : ScheduledPath prog (stationary d.scope) tick s ys b)
    (ra : a.pc = link) (rb : b.pc = link)
    (fa : ∀ e ∈ xs, e.pc ≠ link) (fb : ∀ e ∈ ys, e.pc ≠ link) : xs = ys := by
  induction left generalizing ys with
  | nil =>
    cases right with
    | nil => rfl
    | step => exact False.elim (fb _ List.mem_cons_self ra)
  | @step tick s out op trace live fetched global race frame perm tail ih =>
    cases right with
    | nil => exact False.elim (fa _ List.mem_cons_self rb)
    | @step _ _ _ op' _ _ fetch' _ _ _ _ more =>
      obtain rfl := Option.some.inj (fetched.symm.trans fetch')
      exact congrArg (List.cons _) (ih more ra
        (fun e h => fa e (List.mem_cons_of_mem _ h))
        (fun e h => fb e (List.mem_cons_of_mem _ h)))

def registers (s : State) := CPUProjection (clean s)

def First (d : DecoderLayout) (start : State) (xs : List InstructionObservation) :=
  ∃ last, ScheduledPath (Image.program d.base d.target) (stationary d.scope) 0 start xs last ∧
    last.pc = start.readReg64 .lr ∧ ∀ e ∈ xs, e.pc ≠ start.readReg64 .lr

theorem related (a b : Invocation d) (regs : registers a.cpu = registers b.cpu)
    (visible : ∀ p, d.plan.visible p → a.cpu.mem.read8 p = b.cpu.mem.read8 p) :
    ∃ trace, First d a.cpu trace ∧ First d (clean b.cpu) trace := by
  have mapped := a.mapped
  have loaded := mapped.entry.platformImage mapped.parser mapped.images a.parser a.auth
    (d.extent a.cpu.mem)
  obtain ⟨final,result⟩ := mapped.entry.execute mapped.buffers mapped.parser mapped.images
    a.parser a.auth 0#32
  obtain ⟨trace,run⟩ := traceOfSteps result.path result.returned.running loaded.scalar
  have safe := d.plan.permissions a.cpu.mem
  have first := run.firstReturn safe (by rw [result.returned.pc]; exact mapped.outside)
  have loan : MemoryLoan d.scope (d.view a.cpu).mem b.cpu.mem := by
    change MemoryLoan d.scope (d.plan.project a.cpu.mem) b.cpu.mem
    rw [d.plan.independent a.cpu.mem visible]
    exact d.plan.loan _ b.permissions
  obtain ⟨x,left,cpu,_⟩ := run.schedule safe (stationary d.scope) 0 a.cpu rfl
    (d.plan.loan a.cpu.mem a.permissions)
  obtain ⟨y,right,cpu',_⟩ := (clean_trace run loaded).schedule safe (stationary d.scope) 0
    (clean b.cpu) regs loan
  have one : final.pc = a.cpu.readReg64 .lr := result.returned.pc
  have two : final.pc = (clean b.cpu).readReg64 .lr := by
    rw [one,← read64 a.cpu .lr]
    exact congrArg (fun s => s.readReg64 .lr) regs
  exact ⟨trace,⟨x,left,(congrArg State.pc cpu).symm.trans one,one ▸ first⟩,
    ⟨y,right,(congrArg State.pc cpu').symm.trans two,two ▸ first⟩⟩

theorem First.unique {s : State} {xs ys} (a : First d s xs) (b : First d s ys) :
    xs = ys := by
  obtain ⟨_,one,ra,fa⟩ := a
  obtain ⟨_,two,rb,fb⟩ := b
  exact Architectural.unique one two ra rb fa fb

theorem paired (a b : Invocation d) (regs : registers a.cpu = registers b.cpu)
    (visible : ∀ p, d.plan.visible p → a.cpu.mem.read8 p = b.cpu.mem.read8 p)
    {xs ys x y} (one : a.Scheduled (stationary d.scope) 0 xs x)
    (two : b.Scheduled (stationary d.scope) 0 ys y) : xs = ys := by
  obtain ⟨_,la,lb⟩ := related a b regs visible
  obtain ⟨_,ra,rb⟩ := related b b rfl (fun _ _ => rfl)
  exact (la.unique ⟨x,one⟩).symm.trans ((lb.unique rb).trans (ra.unique ⟨y,two⟩))

end Discv5.ENRDecode.ARM64.Architectural
