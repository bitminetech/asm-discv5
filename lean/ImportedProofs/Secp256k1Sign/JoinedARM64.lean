import ImportedProofs.Secp256k1Sign.SuffixARM64
import Proofs.Discv5IDVerifyARM64Interleave

namespace Discv5.IDSign.ARM64
open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (Authority CallAccess)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Discv5.Hash.ARM64 (ScheduledPath)
open Crypto.Secp256k1.Sign.ARM64 (Interleaved instructionBudget)
open Discv5.Imported.Secp256k1Sign.Supplier (status)
open Discv5.IDVerify.ARM64 (leave)

set_option maxHeartbeats 3800000
set_option maxRecDepth 32000
attribute [local irreducible] IDSign.reference Crypto.Secp256k1.Sign.reference

abbrev Peers (layout : LinkLayout) (s : State) :=
  BorrowEnvironment (callScope layout s) (fun _ => True)

def beforeBound := 817 + 5 + hashInstructionBound + 4
def afterBound := 3 + leave.length

structure Resources (layout : LinkLayout) (s : State) (a : Authority) : Prop where
  entry : CallerEntry layout s
  digest : DigestLinked layout s
  signer : SignImages s (signAddress s.pc layout) a
  buffers : Buffers s
  permissions : ScopedPermissions (callScope layout s) s.mem
  apart : (output s).Disjoint (wrapperCode s)

variable {layout : LinkLayout} {s : State} {a : Authority} {env : Peers layout s}
  {tick : Nat} {c : Nested false .linux (signAddress s.pc layout)}
  {prior actual out : State} {before middle : List InstructionObservation}

theorem Returned.transfer {serial : State} {rc : BitVec 64}
    (h : Returned s serial rc) (entry : CallerEntry layout s)
    (cpu : CPUProjection serial = CPUProjection out)
    (mem : SameCellsOn (callScope layout s).protected serial.mem out.mem) : Returned s out rc := by
  have read (r : Reg) : serial.readReg64 r = out.readReg64 r := congrArg (·.readReg64 r) cpu
  have same (i : Nat) (hi : i < 64) :
      out.mem.cells (s.readReg64 .x4 + BitVec.ofNat 64 i) =
      serial.mem.cells (s.readReg64 .x4 + BitVec.ofNat 64 i) :=
    (mem _ (.inr (.inr (caller_region_contains_offset _ entry.outputGrant.valid i hi)))).symm
  refine ⟨(congrArg State.pc cpu).symm.trans h.pc, (congrArg State.sp cpu).symm.trans h.stack,
    fun i => (read _).symm.trans (h.saved i), (read _).symm.trans h.result,
    ⟨h.output.code, ?_, ?_⟩, (congrArg State.status cpu).symm.trans h.live⟩
  · exact fun failed i => (same i.val i.isLt).trans (h.output.failure failed i)
  · intro b success
    obtain ⟨size, bytes⟩ := h.output.success b success
    refine ⟨size, fun i => ?_⟩
    have equal := same i.val (i.isLt.trans_eq size)
    simpa only [Memory.read8, equal] using bytes i

structure Entered (layout : LinkLayout) (s : State) (a : Authority) (fpcr : BitVec 32)
    (env : Peers layout s) (tick : Nat) (before : List InstructionObservation)
    (prior actual : State) (c : Nested false .linux (signAddress s.pc layout)) : Prop where
  run : ScheduledPath (program s.pc layout) env tick s before actual
  bounded : before.length ≤ beforeBound
  serial : Discv5.IDVerify.ARM64.FetchedTrace (program s.pc layout) s before c.cpu
  safe : ∀ e ∈ before, CallAccess (prefixScope layout s) (observedAccessEvent e)
  hash : Hashed s prior
  call : Launch layout s.pc prior (inputs s) c
  loan : Loan c (callScope layout s)
  control : c.fpcr = fpcr
  authority : c.authority = a
  cpu : CPUProjection c.cpu = CPUProjection actual
  memory : SameCellsOn (callScope layout s).protected c.cpu.mem actual.mem

theorem Resources.enter (r : Resources layout s a) (fpcr : BitVec 32)
    (env : Peers layout s) (tick : Nat) :
    ∃ before prior actual c, Entered layout s a fpcr env tick before prior actual c := by
  obtain ⟨prior,c,⟨events,run,bounded,safe⟩,hash,call,loan,ctrl,auth⟩ :=
    r.entry.launch r.digest r.signer r.buffers r.permissions fpcr
  have live := call.dispatches.live.trans hash.live
  obtain ⟨actual,path,cpu,mem⟩ := run.scheduled_for (wrapper_eval _ _) live (fun e hit => prefix_access (safe e hit)) env tick s rfl (fun _ _ => rfl)
  exact ⟨events,prior,actual,c,path,bounded,run,safe,hash,call,loan,ctrl,auth,cpu,mem⟩

/-- The clock for each segment advances by the actual number of retired
    instructions. The same environment supplies every intervening step. -/
structure Execution (layout : LinkLayout) (s : State) (a : Authority) (env : Peers layout s)
    (tick : Nat) (before middle after : List InstructionObservation) (actual out final : State) : Prop where
  prefixRun : ScheduledPath (program s.pc layout) env tick s before actual
  signerRun : Interleaved false .linux (signAddress s.pc layout) a env
    (tick + before.length) actual middle out
  suffixRun : ScheduledPath (program s.pc layout) env (tick + before.length + middle.length) out after final
  bound : (before ++ middle ++ after).length ≤ beforeBound +
    instructionBudget false .linux (signAddress s.pc layout) + afterBound
  access : ∀ e ∈ before ++ middle ++ after, CallAccess (callScope layout s) (observedAccessEvent e)

theorem Entered.finish_serial {fpcr} (h : Entered layout s a fpcr env tick before prior actual c)
    (r : Resources layout s a)
    (run : Scheduled c env (tick + before.length) actual middle out) :
    ∃ after final, Execution layout s a env tick before middle after actual out final ∧
      Returned s final (out.readReg64 .x0) ∧
      Discv5.IDVerify.ARM64.FetchedTrace (program s.pc layout) out after (doneState (translate out)) := by
  obtain ⟨after,tail,bound,grants⟩ := run.suffix h.call r.entry h.hash r.apart
  have done := run.returned h.call r.entry h.hash
  obtain ⟨final,ret,cpu,mem⟩ := tail.scheduled_for (wrapper_eval _ _) done.live grants env
    (tick + before.length + middle.length) out rfl (fun _ _ => rfl)
  refine ⟨after,final,⟨h.run, ?_,ret,?_,?_⟩,done.transfer r.entry cpu mem,tail⟩
  · rw [← h.authority]; exact run.1
  · rw [List.length_append,List.length_append]
    exact Nat.add_le_add (Nat.add_le_add h.bounded run.2.2.2.1) bound
  · intro e he
    simp only [List.mem_append] at he
    exact he.elim (fun member => member.elim (fun hit => prefix_access (h.safe e hit)) (run.2.2.2.2 e)) (grants e)

theorem Entered.finish {fpcr} (h : Entered layout s a fpcr env tick before prior actual c)
    (r : Resources layout s a)
    (run : Scheduled c env (tick + before.length) actual middle out) :
    ∃ after final, Execution layout s a env tick before middle after actual out final ∧
      Returned s final (out.readReg64 .x0) := by
  obtain ⟨after,final,path,done,_⟩ := h.finish_serial r run
  exact ⟨after,final,path,done⟩

end Discv5.IDSign.ARM64
