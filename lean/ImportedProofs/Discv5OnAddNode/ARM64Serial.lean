import ImportedProofs.Discv5OnAddNode.ARM64Invocation
import Equal.Discv5ENRDecodeARM64

namespace Discv5.OnAddNode.ARM64
open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.Baseline (BorrowScope borrow_accesses_race_free)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Discv5.Hash.ARM64 (ScheduledPath stationary)
open Discv5.ENRDecode.ARM64

set_option maxRecDepth 14000
set_option maxHeartbeats 2200000

/-- A stationary environment retains the entire physical frame, including
    the handler's saved registers outside the decoder's borrow. -/
theorem realize {prog s trace out} {scope : BorrowScope}
    (run : ScalarTrace prog s trace out) (rules : ScopedPermissions scope s.mem)
    (tick : Nat) (t : State) (cpu : CPUProjection s = CPUProjection t)
    (loan : MemoryLoan scope s.mem t.mem) :
    ∃ last, ScheduledPath prog (stationary scope) tick t trace last ∧
      ScalarTrace prog t trace last ∧ CPUProjection out = CPUProjection last ∧
      MemoryLoan scope out.mem last.mem := by
  induction run generalizing t tick with
  | done s live =>
    exact ⟨t,.nil _ _,.done _ ((congrArg State.status cpu).symm.trans live),cpu,loan⟩
  | @next s out op trace ok live fetched tail ih =>
    have pc : t.pc = s.pc := (congrArg State.pc cpu).symm
    have fetch : prog.fetchMem t.mem t.pc = some op := by
      rw [pc]
      exact scalarFetch fetched (fun p x => loan.executable p (rules.execute p x) x)
    obtain ⟨regs,global⟩ := loan.project rules cpu ok tail.live
    have next := loan.after cpu ok tail.live regs
    have running : t.status = .Running := (congrArg State.status cpu).symm.trans live
    have runNext : (replayExec op t).status = .Running := (congrArg State.status regs).symm.trans tail.live
    have grant := scalarBorrow rules ok fetched tail.live
    rw [observation_of_cpu_projections op s t cpu regs] at grant ⊢
    have safe := borrow_accesses_race_free _ _ _ grant ((stationary scope).accesses tick t trivial)
    have frame (p : BitVec 64) (outside : ¬scope.exclusive p) :=
      scalarOutside ok t runNext p (fun write => outside (grant.2.1 p write))
    obtain ⟨last,path,actual,after,mem⟩ := ih (rules.transport (scalarPerm ok _)) (tick+1) _ regs next
    exact ⟨last,.step running fetch global safe frame (scalarPerm ok _) path,
      .next ok running fetch actual,after,mem⟩

theorem serial {d : DecoderLayout} (c : Invocation d) :
    ∃ last trace, c.Scheduled (stationary d.scope) 0 trace last ∧ c.Publication last ∧
      ScheduledResult d.base d.target d.scratch d.out c.wire (stationary d.scope) 0 c.cpu trace last ∧
      ScalarTrace (Image.program d.base d.target) c.cpu trace last := by
  have m := c.mapped
  have loaded := m.entry.platformImage m.parser m.images c.parser c.auth (d.extent c.cpu.mem)
  obtain ⟨final,result⟩ := m.entry.execute m.buffers m.parser m.images c.parser c.auth 0#32
  obtain ⟨trace,run⟩ := traceOfSteps result.path result.returned.running loaded.scalar
  have rules := d.plan.permissions c.cpu.mem
  have first := run.firstReturn rules (by rw [result.returned.pc]; exact m.outside)
  have cpu : CPUProjection (d.view c.cpu) = CPUProjection c.cpu := rfl
  obtain ⟨last,path,actual,after,mem⟩ :=
    realize run rules 0 c.cpu cpu (d.plan.loan c.cpu.mem c.permissions)
  obtain ⟨published,ready⟩ := result.publish loaded.scalar mem m.entry.result.1 m.entry.result.2.1
    (fun a h => d.buffers a (.inr h))
  have returned := result.returned.move cpu after
  have bound := run.bounded rules first
  rw [result.returned.pc] at first
  have frame := scheduledCells path
  refine ⟨last,trace,⟨path,returned.pc,first⟩,⟨returned.status,published,ready,?_⟩,
    ⟨path,returned,movePlatform (run.platform loaded) cpu after,first,bound,run.borrowed rules,
      run.raceFree rules _,published,ready,frame⟩,actual⟩
  intro small a hit
  exact frame a (d.buffers a hit) (d.shortFrame small m.entry.layout a hit)

theorem retained {prog scope tick s trace last}
    (path : ScheduledPath prog (stationary scope) tick s trace last) :
    GlobalTail last = GlobalTail s ∧ (∀ a, last.mem.perm a = s.mem.perm a) ∧
      ∀ a, ¬scope.exclusive a → last.mem.cells a = s.mem.cells a := by
  induction path with
  | nil => exact ⟨rfl,fun _ => rfl,fun _ _ => rfl⟩
  | step _ _ global _ frame perm _ ih =>
    exact ⟨ih.1.trans global,fun a => (ih.2.1 a).trans (perm a),
      fun a h => (ih.2.2 a h).trans (frame a h)⟩

theorem kept_machine {s t : State} (global : GlobalTail t = GlobalTail s)
    (sys : Crypto.P256.ModPow.ARM64.SystemFrame s t) (live : t.status = s.status) :
    NodeFind.ARM64.keptMachine t = NodeFind.ARM64.keptMachine s := by
  obtain ⟨_,vectors,flags,thread⟩ := sys
  cases s
  cases t
  simp only [NodeFind.ARM64.keptMachine,GlobalTail,CPUOverlay,State.mk.injEq,true_and] at global ⊢
  tauto

end Discv5.OnAddNode.ARM64
