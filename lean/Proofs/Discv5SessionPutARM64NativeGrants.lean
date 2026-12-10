import Proofs.Discv5SessionPutARM64PlatformStep
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline
set_option maxRecDepth 16384

theorem replay_starts_running {base stop : Address} {s t : State} {events : List Access}
    (run : Replay base stop s events t) (last : t.status = .Running) : s.status = .Running := by
  cases run with
  | done => exact last
  | next live => exact live

theorem actual_step_grants (base : Address) (s : State) (i : Instr)
    (nextLive : ((program base).evalInst i s).status = .Running) :
    (∀ width size signed rt mode, i = .ldr width size signed rt mode →
      s.mem.canRead (evalAddrMode s mode).1 size.bytes = true) ∧
    (∀ size rt mode, i = .str size rt mode →
      s.mem.canWrite (evalAddrMode s mode).1 size.bytes = true) ∧
    (∀ rt1 rt2 mode, i = .ldp .W64 false rt1 rt2 mode →
      s.mem.canRead (evalAddrMode s mode).1 8 = true ∧ s.mem.canRead ((evalAddrMode s mode).1+8#64) 8 = true) ∧
    (∀ rt1 rt2 mode, i = .stp .W64 rt1 rt2 mode →
      s.mem.canWrite (evalAddrMode s mode).1 8 = true ∧ s.mem.canWrite ((evalAddrMode s mode).1+8#64) 8 = true) := by
  constructor
  · intro width size signed rt mode eq
    subst i
    cases grant : s.mem.canRead (evalAddrMode s mode).1 size.bytes with
    | true => rfl
    | false =>
      simp only [Program.evalInst,execInstWithSvc,execLdr,grant] at nextLive
      split at nextLive <;> simp [State.setStatus] at nextLive
  constructor
  · intro size rt mode eq
    subst i
    cases grant : s.mem.canWrite (evalAddrMode s mode).1 size.bytes with
    | true => rfl
    | false =>
      simp only [Program.evalInst,execInstWithSvc,execStr,grant] at nextLive
      split at nextLive <;> simp [State.setStatus] at nextLive
  constructor
  · intro rt1 rt2 mode eq
    subst i
    cases a : s.mem.canRead (evalAddrMode s mode).1 8 <;>
      cases b : s.mem.canRead ((evalAddrMode s mode).1+8#64) 8 <;> simp_all [Program.evalInst,execInstWithSvc,execLdp]
    all_goals split at nextLive <;> simp [State.setStatus] at nextLive
  · intro rt1 rt2 mode eq
    subst i
    cases a : s.mem.canWrite (evalAddrMode s mode).1 8 <;>
      cases b : s.mem.canWrite ((evalAddrMode s mode).1+8#64) 8 <;> simp_all [Program.evalInst,execInstWithSvc,execStp]
    all_goals split at nextLive <;> simp [State.setStatus] at nextLive

theorem fetch_exec_grant {base : Address} {s : State} {i : Instr}
    (fetch : (program base).fetchMem s.mem s.pc = some i) : s.mem.canExec s.pc 4 = true := by
  cases grant : s.mem.canExec s.pc 4 with
  | true => rfl
  | false => simp [Program.fetchMem,grant] at fetch

end Discv5.SessionPut.ARM64
