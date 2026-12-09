import Models.Discv5IPLANRISCV64Flow
import Proofs.Discv5IPLANRISCV64Scalar

namespace Discv5.IPLAN.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine)

def AgreesOn (s : Machine) (rf : Registers) (available : List GPR) : Prop :=
  ∀ r ∈ available, r.read s = some (rf r)

theorem agreesOn_write {s : Machine} {rf : Registers} {available : List GPR}
    (known : AgreesOn s rf available) (zero : GPR.zero ∈ available) (r : GPR) (v : Address) :
    AgreesOn (r.write s v) (setReg rf r v) (r :: available) := by
  intro i member
  by_cases same : i = r
  · subst i
    cases r
    · exact known .zero zero
    · exact read_put s .x1 v
    · exact read_put s .x5 v
    · exact read_put s .x10 v
    · exact read_put s .x11 v
    · exact read_put s .x12 v
    · exact read_put s .x13 v
    · exact read_put s .x14 v
    · exact read_put s .x15 v
    · exact read_put s .x16 v
  · have old : i.read s = some (rf i) := known i (by simpa [same] using member)
    have result : setReg rf r v i = rf i := by simp [setReg, same]
    rw [result]
    cases r <;> cases i
    all_goals
      first
      | exact (same rfl).elim
      | exact old
      | simp only [GPR.read, GPR.write] at old ⊢
        rw [read_put_other _ _ _ _ (by decide)]
        exact old

theorem agreesOn_putNext {s : Machine} {rf : Registers} {available : List GPR}
    (known : AgreesOn s rf available) (v : Address) :
    AgreesOn (put s .nextPC v) rf available := by
  intro r member
  have old := known r member
  cases r
  · exact old
  all_goals
    simp only [GPR.read] at old ⊢
    rw [read_put_other _ _ _ _ (by decide)]
    exact old

theorem agreesOn_putPC {s : Machine} {rf : Registers} {available : List GPR}
    (known : AgreesOn s rf available) (v : Address) :
    AgreesOn (put s .PC v) rf available := by
  intro r member
  have old := known r member
  cases r
  · exact old
  all_goals
    simp only [GPR.read] at old ⊢
    rw [read_put_other _ _ _ _ (by decide)]
    exact old

theorem GPR.read_write_other (s : Machine) (dst src : GPR) (v : Address) (different : src ≠ dst) :
    src.read (dst.write s v) = src.read s := by
  cases dst <;> cases src
  all_goals
    first
    | exact (different rfl).elim
    | rfl
    | exact read_put_other _ _ _ _ (by decide)

theorem GPR.read_putPC (s : Machine) (r : GPR) (v : Address) :
    r.read (put s .PC v) = r.read s := by
  cases r
  all_goals first | rfl | exact read_put_other _ _ _ _ (by decide)

/-- Registers read by a decoded local instruction, including control flow. -/
def Local.sources : Local → List GPR
  | .add _ src _ | .mask _ src _ | .shl _ src _ | .shr _ src _
  | .byte _ src _ | .word _ src _ => [src]
  | .branch lhs rhs _ _ => [lhs, rhs]
  | .returnToLink => [.ra]
  | .upper _ _ | .jump _ => []

/-- Registers made available by a local instruction. -/
def Local.destinations : Local → List GPR
  | .add dst _ _ | .mask dst _ _ | .shl dst _ _ | .shr dst _ _
  | .upper dst _ | .byte dst _ _ | .word dst _ _ => [dst]
  | .branch _ _ _ _ | .jump _ | .returnToLink => []

structure PartialScalarResult (s after : Machine) (rf : Registers)
    (available written : List GPR) (target : Address) : Prop where
  known : AgreesOn after rf available
  untouched : ∀ r, r ∉ written → r.read after = r.read s
  next : after.regs.get? .nextPC = some target
  memory : after.mem = s.mem
  kept : Kept s after

theorem native_scalar_on {place : Placement} {base p : Address} {initial s : Machine}
    (boundary : LinuxBoundary place base p initial) (live : Stable place base p initial s)
    (op : Local) (scratch : op.allowedDest) (rf : Registers) (available : List GPR)
    (known : AgreesOn s rf available) (zero : GPR.zero ∈ available)
    (sources : ∀ r ∈ op.sources, r ∈ available) (cur next : Address)
    (atPC : s.regs.get? .PC = some cur) (atNext : s.regs.get? .nextPC = some next)
    (loan : ReadGranted p (op.read rf))
    (aligned : Sail.BitVec.access (op.target rf cur next) 0 = 0#1) :
    ∃ after, (executeScalar op.lower).run s = .ok (.Retire_Success ()) after ∧
      PartialScalarResult s after (op.update rf place.mapping) (op.destinations ++ available) op.destinations
        (op.target rf cur next) := by
  have stored (dst : GPR) (v : Address) (permit : dst ≠ .ra) :
      PartialScalarResult s (dst.write s v) (setReg rf dst v) (dst :: available) [dst] next :=
    ⟨agreesOn_write known zero dst v, (fun r other => GPR.read_write_other s dst r v (by simpa using other)),
      (dst.next_write s v).trans atNext,
      dst.mem_write s v, dst.write_keeps s v permit⟩
  have updated (target : Address) : PartialScalarResult s (put s .nextPC target) rf available [] target :=
    ⟨agreesOn_putNext known target, (fun r _ => by
      cases r; all_goals first | rfl | exact read_put_other _ _ _ _ (by decide)),
      read_put s .nextPC target, rfl, put_keeps s .nextPC target rfl⟩
  cases op with
  | add dst src imm =>
    have source := known src (sources src (by simp [Local.sources]))
    exact ⟨_, run_add s rf dst src source imm, stored dst _ scratch⟩
  | mask dst src imm =>
    have source := known src (sources src (by simp [Local.sources]))
    exact ⟨_, run_mask s rf dst src source imm, stored dst _ scratch⟩
  | shl dst src amount =>
    have source := known src (sources src (by simp [Local.sources]))
    exact ⟨_, run_shl s rf dst src source amount, stored dst _ scratch⟩
  | shr dst src amount =>
    have source := known src (sources src (by simp [Local.sources]))
    exact ⟨_, run_shr s rf dst src source amount, stored dst _ scratch⟩
  | upper dst imm =>
    exact ⟨_, run_upper s dst imm, stored dst _ scratch⟩
  | byte dst src imm =>
    have source := known src (sources src (by simp [Local.sources]))
    have grant := loan _ _ rfl
    exact ⟨_, run_byte boundary live rf dst src source imm grant.1, stored dst _ scratch⟩
  | word dst src imm =>
    have source := known src (sources src (by simp [Local.sources]))
    have grant := loan _ _ rfl
    exact ⟨_, run_word boundary live rf dst src source imm grant.1 (grant.2 rfl), stored dst _ scratch⟩
  | branch lhs rhs sense off =>
    have left := known lhs (sources lhs (by simp [Local.sources]))
    have right := known rhs (sources rhs (by simp [Local.sources]))
    change Sail.BitVec.access
      (if (rf lhs == rf rhs) == sense then cur + off.signExtend 64 else next) 0 = 0#1 at aligned
    have alignedTaken (taken : ((rf lhs == rf rhs) == sense) = true) :
        Sail.BitVec.access (cur + off.signExtend 64) 0 = 0#1 := by rwa [if_pos taken] at aligned
    have executed := run_branch s rf lhs rhs left right sense off cur atPC alignedTaken (boundary.profile s live).1
    let taken := ((rf lhs == rf rhs) == sense) = true
    let jumpTo := cur + off.signExtend 64
    refine ⟨if taken then put s .nextPC jumpTo else s, executed, ?_⟩
    change PartialScalarResult s (if taken then put s .nextPC jumpTo else s) rf available []
      (if taken then jumpTo else next)
    by_cases condition : taken
    · rw [if_pos condition, if_pos condition]; exact updated _
    · rw [if_neg condition, if_neg condition]; exact ⟨known, (fun _ _ => rfl), atNext, rfl, Kept.refl _⟩
  | jump off =>
    exact ⟨_, run_jump s off cur next atPC atNext aligned (boundary.profile s live).1, updated _⟩
  | returnToLink =>
    have link := known .ra (sources .ra (by simp [Local.sources]))
    exact ⟨_, run_link_return s (rf .ra) next link atNext aligned
      (boundary.profile s live).1 (boundary.profile s live).2, updated _⟩

/-- Check both outcomes of each branch, independently of operand values. -/
def definedPaths : Nat → Slot → List GPR → Bool
  | 0, _, _ => false
  | fuel + 1, i, available =>
    let op := localAt i
    let next := op.destinations ++ available
    op.sources.all (fun r => decide (r ∈ available)) &&
      match control i with
      | .advance following => definedPaths fuel following next
      | .branch taken fall => definedPaths fuel taken next && definedPaths fuel fall next
      | .returnToLink => true

theorem definedPaths_sources {fuel : Nat} {i : Slot} {available : List GPR}
    (safe : definedPaths (fuel + 1) i available = true) :
    ∀ r ∈ (localAt i).sources, r ∈ available := by
  simp only [definedPaths, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at safe
  exact safe.1

theorem definedPaths_advance {fuel : Nat} {i following : Slot} {available : List GPR}
    (safe : definedPaths (fuel + 1) i available = true)
    (edge : control i = .advance following) :
    definedPaths fuel following ((localAt i).destinations ++ available) = true := by
  simp only [definedPaths, edge, Bool.and_eq_true] at safe
  exact safe.2

theorem definedPaths_branch {fuel : Nat} {i taken fall : Slot} {available : List GPR}
    (safe : definedPaths (fuel + 1) i available = true)
    (edge : control i = .branch taken fall) :
    definedPaths fuel taken ((localAt i).destinations ++ available) = true ∧
    definedPaths fuel fall ((localAt i).destinations ++ available) = true := by
  simp only [definedPaths, edge, Bool.and_eq_true] at safe
  exact safe.2

theorem definedPaths_successor {fuel : Nat} {i j : Slot} {available : List GPR} {rf : Registers}
    (safe : definedPaths (fuel + 1) i available = true)
    (edge : successor i rf = some j) :
    definedPaths fuel j ((localAt i).destinations ++ available) = true := by
  cases kind : control i with
  | advance following =>
    have same : following = j := by simpa [successor, choose, kind] using edge
    subst j
    exact definedPaths_advance safe kind
  | branch taken fall =>
    have both := definedPaths_branch safe kind
    simp only [successor, choose, kind] at edge
    cases loc : localAt i <;> simp_all
    split at edge <;> simp_all
  | returnToLink =>
    simp [successor, choose, kind] at edge

theorem entry_defined_paths : definedPaths 53 0 [.zero, .ra, .a0] = true := by
  decide +kernel

end Discv5.IPLAN.RISCV64
