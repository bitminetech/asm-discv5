import ImportedProofs.Discv5ENRDecode.ARM64CryptoObservedReplay
import ImportedProofs.Discv5ENRDecode.ARM64Fetch

namespace Discv5.ENRDecode.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

/-- This condition concerns only the static executable bytes. Neither register
    values nor any execution of the decoder occur in it. -/
def ScalarImage (prog : Program) (m : Memory) : Prop :=
  ∀ pc op, prog.fetchMem m pc = some op → Operation op ∧ (∀ h imm, op ≠ .system h imm)

theorem scalarPerm {op : Instr} (ok : Operation op) (s : State) (p : BitVec 64) :
    (replayExec op s).mem.perm p = s.mem.perm p := by
  cases ok with
  | localStep allowed => exact Crypto.Poly1305.ARM64.local_permissions _ allowed s p
  | call => rfl
  | pure effect => exact congrArg (·.perm p) (effect.keepsMemory s)

theorem scalarAccess {op : Instr} (ok : Operation op) (s : State)
    (live : (replayExec op s).status = .Running) :
    ∀ a ∈ dataAccesses op s, a.Allowed s.mem := by
  cases ok with
  | localStep allowed => exact Crypto.Poly1305.ARM64.local_accesses _ s allowed live
  | call => simp [dataAccesses]
  | pure effect => simp [effect.noAccess]

theorem scalarOutside {op : Instr} (ok : Operation op) (s : State)
    (live : (replayExec op s).status = .Running) (p : BitVec 64)
    (outside : ¬ (observedAccessEvent (instructionObservation op s)).writes p) :
    (replayExec op s).mem.cells p = s.mem.cells p := by
  cases ok with
  | localStep allowed =>
    exact replayExec_cellsOutside s op p (cryptoReplayClass _ allowed) live
      (fun h => outside ((observationWrites_iff _ _).mp h))
  | call => rfl
  | pure effect => exact congrArg (·.cells p) (effect.keepsMemory s)

theorem scalarWrite {op : Instr} {s : State} (ok : Operation op)
    (live : (replayExec op s).status = .Running) {p : BitVec 64}
    (write : (observedAccessEvent (instructionObservation op s)).writes p) :
    ((s.mem.perm p).w && !(s.mem.perm p).x) = true := by
  obtain ⟨a, ha, store, i, hi, rfl⟩ := write
  have grant := scalarAccess ok s live a ha
  simp only [DataAccess.Allowed, store, if_true, Memory.canWrite] at grant
  exact (allPerm_true_iff _ _ _ _).mp grant i hi

theorem scalarFetch {prog : Program} {m n : Memory} {pc : BitVec 64} {op : Instr}
    (fetched : prog.fetchMem m pc = some op)
    (rel : ∀ p, (m.perm p).x = true → (n.perm p).x = true ∧ m.read8 p = n.read8 p) :
    prog.fetchMem n pc = some op := by
  have access := fetchMem_some_canExec _ _ _ _ fetched
  have atByte (i : Nat) (h : i < 4) :=
    rel _ ((allPerm_true_iff _ _ _ _).mp access i h)
  have exec : n.canExec pc 4 = true :=
    (allPerm_true_iff _ _ _ _).mpr (fun i h => (atByte i h).1)
  have first := (atByte 0 (by decide)).2
  simp only [BitVec.add_zero] at first
  have word : m.read32 pc = n.read32 pc := by
    simp only [Memory.read32, BitVec.add_zero, first, (atByte 1 (by decide)).2,
      (atByte 2 (by decide)).2, (atByte 3 (by decide)).2]
  simpa only [Program.fetchMem, access, exec, word] using fetched

theorem ScalarImage.stable {prog : Program} {s : State} {op : Instr}
    (image : ScalarImage prog s.mem) (ok : Operation op)
    (live : (replayExec op s).status = .Running) :
    ScalarImage prog (replayExec op s).mem := by
  intro pc next fetched
  apply image pc next
  apply scalarFetch fetched
  intro p executable
  rw [scalarPerm ok] at executable
  refine ⟨executable, ?_⟩
  have cell := scalarOutside ok s live p (by
    intro write
    have h := scalarWrite ok live write
    simp [executable] at h)
  unfold Memory.read8
  rw [cell]

inductive ScalarTrace (prog : Program) : State → List InstructionObservation → State → Prop where
  | done (s : State) (live : s.status = .Running) : ScalarTrace prog s [] s
  | next {s out op trace} (ok : Operation op) (live : s.status = .Running)
      (fetched : prog.fetchMem s.mem s.pc = some op)
      (tail : ScalarTrace prog (replayExec op s) trace out) :
      ScalarTrace prog s (instructionObservation op s :: trace) out

theorem ScalarTrace.live {prog s trace out} (run : ScalarTrace prog s trace out) :
    s.status = .Running := by cases run <;> assumption

private theorem pathLive {prog : Program} {s t : State} (path : Steps prog s t)
    (live : t.status = .Running) : s.status = .Running := by
  cases path with
  | refl => exact live
  | step step _ => cases step <;> assumption

private theorem evalScalar (prog : Program) (op : Instr) (s : State)
    (plain : ∀ h imm, op ≠ .system h imm) : prog.evalInst op s = replayExec op s := by
  cases op <;> first | rfl | exact (plain _ _ rfl).elim

theorem traceOfSteps {base target s t} (path : Steps (Image.program base target) s t)
    (live : t.status = .Running) (image : ScalarImage (Image.program base target) s.mem) :
    ∃ trace, ScalarTrace (Image.program base target) s trace t := by
  induction path with
  | refl => exact ⟨[], .done _ live⟩
  | @step s mid out step rest ih =>
    have running := pathLive rest live
    cases step with
    | @exec op before fetch =>
      obtain ⟨ok, plain⟩ := image _ _ fetch
      rw [evalScalar _ _ _ plain] at running ih
      obtain ⟨trace, tail⟩ := ih live (image.stable ok running)
      exact ⟨_, .next ok before fetch tail⟩
    | halt_unmapped => exact ExecStatus.noConfusion running
    | extern _ h _ _ => simp [Image.noHooks] at h
    | extern_fault _ h _ => simp [Image.noHooks] at h

end Discv5.ENRDecode.ARM64
