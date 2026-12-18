import Equal.Discv5DeriveKeysARM64
import ImportedProofs.Discv5OnAddNode.ARM64Serial

namespace Discv5.DeriveKeys.ARM64
open Arm64 Crypto.ARM64.Imported
open ENRDecode.ARM64 (ScalarTrace MemoryLoan)
open Hash.ARM64 (stationary ScheduledPath)

variable {layout : LinkLayout} {s t : State} {xs : List InstructionObservation}

theorem FetchedTrace.scalar {base : Address}
    (path : FetchedTrace (program base layout) s xs t) (live : t.status = .Running) :
    ScalarTrace (program base layout) s xs t := by
  induction path with
  | nil => exact .done _ live
  | cons allowed running fetched tail ih =>
    refine .next allowed running fetched ?_
    rw [wrapper_eval] at ih
    exact ih live

private theorem scalar_same {p : Program} {u : State} {ys : List InstructionObservation}
    (one : ScalarTrace p s xs t) (two : ScalarTrace p s ys u) (len : xs.length = ys.length) :
    t = u := by
  induction one generalizing ys u with
  | done => cases two with
    | done => rfl
    | next => simp at len
  | next _ _ got _ ih => cases two with
    | done => simp at len
    | next _ _ got' tail =>
      cases Option.some.inj (got.symm.trans got')
      exact ih tail (Nat.succ.inj len)

theorem Invocation.physical (c : Invocation layout) (cpu : CPUProjection c.cpu = CPUProjection s)
    (loan : MemoryLoan (scope layout c.cpu) c.cpu.mem s.mem) :
    ∃ trace out model,
      c.Scheduled (stationary (scope layout c.cpu)) 0 trace model ∧
      ScheduledPath (program c.cpu.pc layout) (stationary (scope layout c.cpu)) 0 s trace out ∧
      ScalarTrace (program c.cpu.pc layout) s trace out ∧
      ScalarTrace (program c.cpu.pc layout) c.cpu trace model ∧
      CPUProjection model = CPUProjection out ∧
      MemoryLoan (scope layout c.cpu) model.mem out.mem := by
  obtain ⟨_,⟨m⟩⟩ := c.entry.sequence
  have run := m.native c.code
  have trace := run.scalar m.completed.live
  obtain ⟨out,path,actual,after,mem⟩ := OnAddNode.ARM64.realize trace c.rights 0 s cpu loan
  obtain ⟨other,model,second,eq,_⟩ := OnAddNode.ARM64.realize trace c.rights 0 c.cpu rfl
    (by exact ⟨fun _ _ h => h,fun _ _ h => h,fun _ _ h => ⟨h,rfl⟩,fun _ _ h => ⟨h,rfl⟩⟩)
  refine ⟨m.events,out,_,⟨model,(congrArg State.pc eq).symm.trans m.completed.pc,run.before c.code.external⟩,
    path,actual,second,eq.symm.trans after,?_⟩
  rw [← scalar_same trace second rfl]
  exact mem

end Discv5.DeriveKeys.ARM64
