import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.SetTheory.Cardinal.Finite
import ImportedProofs.Discv5ENRDecode.ARM64LoanSchedule

namespace Discv5.ENRDecode.ARM64
open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

/-- A finite snapshot of the running scalar machine. The system tail is
    invariant under the allowed scalar instructions. -/
abbrev MachineSnapshot :=
  (BitVec 5 → BitVec 64) × (BitVec 5 → BitVec 128) × BitVec 64 × BitVec 64 ×
    PState × (BitVec 64 → Option (Option Perm × BitVec 8)) × BitVec 64 × BitVec 32

def snapshot (s : State) : MachineSnapshot :=
  (s.regs.regs, s.vregs.regs, s.sp, s.pc, s.pstate, s.mem.cells, s.tpidrEl0, s.fpsr)

private def restore (x : MachineSnapshot) (globals : State) : State :=
  let (regs, vec, sp, pc, flags, cells, thread, fpsr) := x
  { globals with
    regs := ⟨regs⟩, vregs := ⟨vec⟩, sp, pc, pstate := flags,
    mem := ⟨cells⟩, tpidrEl0 := thread, fpsr, status := .Running }

private theorem restore_snapshot (s : State) (live : s.status = .Running) :
    restore (snapshot s) (GlobalTail s) = s := by
  cases s
  dsimp only at live
  subst_vars
  rfl

/-- A uniform architectural instruction ceiling, independent of the
    record, physical memory contents, peer schedule and starting clock. -/
noncomputable def instructionCeiling : Nat := Nat.card MachineSnapshot

private theorem snapshotsFinite : Finite MachineSnapshot := by
  letI bv (n : Nat) : Finite (BitVec n) :=
    Finite.of_injective (fun x : BitVec n => x.toFin) (by intro a b h; cases a; cases b; cases h; rfl)
  letI : Finite PState :=
    Finite.of_injective (fun s : PState => (s.n, s.z, s.c, s.v))
      (by intro a b h; cases a; cases b; simp only [Prod.mk.injEq] at h; obtain ⟨rfl,rfl,rfl,rfl⟩ := h; rfl)
  letI : Finite Perm :=
    Finite.of_injective (fun p : Perm => (p.r, p.w, p.x, p.lazyFree, p.anon))
      (by intro a b h; cases a; cases b; simp only [Prod.mk.injEq] at h; obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h; rfl)
  unfold MachineSnapshot
  infer_instance

private theorem ScalarTrace.sameLength {prog s trace out} (path : ScalarTrace prog s trace out)
    (first : ∀ e ∈ trace, e.pc ≠ out.pc)
    {other} (alt : ScalarTrace prog s other out)
    (otherFirst : ∀ e ∈ other, e.pc ≠ out.pc) : trace.length = other.length := by
  induction path generalizing other with
  | done =>
    cases alt with
    | done => rfl
    | next => exact False.elim (otherFirst _ List.mem_cons_self rfl)
  | @next s out op trace _ _ fetch _ ih =>
    cases alt with
    | done => exact False.elim (first _ List.mem_cons_self rfl)
    | @next _ _ op' rest _ _ fetch' tail =>
      have eq : op = op' := Option.some.inj (fetch.symm.trans fetch')
      subst op'
      exact congrArg Nat.succ (ih (fun e he => first _ (List.mem_cons_of_mem _ he)) tail
        (fun e he => otherFirst _ (List.mem_cons_of_mem _ he)))

private theorem ScalarTrace.suffixAt {prog s trace out} {scope : BorrowScope}
    (path : ScalarTrace prog s trace out) (rules : ScopedPermissions scope s.mem)
    (first : ∀ e ∈ trace, e.pc ≠ out.pc) (n : Nat) (fit : n ≤ trace.length) :
    ∃ mid rest, GlobalTail mid = GlobalTail s ∧ ScalarTrace prog mid rest out ∧
      (∀ e ∈ rest, e.pc ≠ out.pc) ∧ rest.length = n := by
  induction path with
  | done => exact ⟨_, _, rfl, .done _ (by assumption), first, Nat.le_antisymm (Nat.zero_le _) fit⟩
  | @next s out op trace ok live fetched tail ih =>
    by_cases full : (instructionObservation op s :: trace).length = n
    · exact ⟨_, _, rfl, .next ok live fetched tail, first, full⟩
    have loan : MemoryLoan scope s.mem s.mem :=
      ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => ⟨h, rfl⟩, fun _ _ h => ⟨h, rfl⟩⟩
    have global := (loan.project (s := s) (t := s) rules rfl ok tail.live).2
    obtain ⟨mid, rest, eq, run, earlier, len⟩ := ih (rules.transport (scalarPerm ok _))
      (fun e he => first e (List.mem_cons_of_mem _ he)) (by rw [List.length_cons] at fit full; omega)
    exact ⟨mid, rest, eq.trans global, run, earlier, len⟩

/-- A repeated live snapshot would give two different lengths to first return
    from the very same state of a deterministic machine. -/
theorem ScalarTrace.bounded {prog s trace out} {scope : BorrowScope}
    (path : ScalarTrace prog s trace out) (rules : ScopedPermissions scope s.mem)
    (first : ∀ e ∈ trace, e.pc ≠ out.pc) : trace.length ≤ instructionCeiling := by
  have witness (i : Fin trace.length) := path.suffixAt rules first i.val i.isLt.le
  choose mid rest global run earlier len using witness
  letI : Finite MachineSnapshot := snapshotsFinite
  have unique : Function.Injective (fun i => snapshot (mid i)) := by
    intro i j same
    change snapshot (mid i) = snapshot (mid j) at same
    have state : mid i = mid j := by
      calc
        mid i = restore (snapshot (mid i)) (GlobalTail (mid i)) := (restore_snapshot _ (run i).live).symm
        _ = restore (snapshot (mid j)) (GlobalTail (mid j)) := by rw [same, global i, global j]
        _ = mid j := restore_snapshot _ (run j).live
    have alt : ScalarTrace prog (mid i) (rest j) out := state.symm ▸ run j
    exact Fin.ext ((len i).symm.trans (((run i).sameLength (earlier i) alt (earlier j)).trans (len j)))
  simpa only [Nat.card_fin, instructionCeiling] using Nat.card_le_card_of_injective _ unique

end Discv5.ENRDecode.ARM64
