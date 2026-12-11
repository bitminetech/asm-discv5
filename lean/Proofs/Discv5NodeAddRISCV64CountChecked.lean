import Proofs.Discv5NodeAddRISCV64CountResult
import Proofs.Discv5NodeAddRISCV64Prelude

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

abbrev CountEnvironment (p : Placement) (t : Machine) (base : Address) :=
  Discv5.Model.NodeCount.RISCV64.ReplayEnvironment (view p t) t (childPC base .count)
    (Discv5.Requirements.NodeCount.RISCV64.scratchExtent t)
    (Discv5.Requirements.NodeCount.RISCV64.tableExtent (view p t) t)

structure CountCallTrace (p : Placement) (s t u : Machine) (base bucket : Address)
    (phase : CountPhase) (events : List Discv5.Model.NodeCount.RISCV64.Observation) : Prop where
  frame : Frame p s t
  loan : StackFrame p s t
  context : t.regs.get? .x10 = some (scratchBase s)
  bucketReg : t.regs.get? .x11 = some bucket
  kindReg : t.regs.get? .x12 = some (phase.kind.signExtend 64)
  pc : t.regs.get? .PC = some (childPC base .count)
  link : t.regs.get? .x1 = some (resumePC base phase.offset)
  child : Discv5.Requirements.NodeCount.RISCV64.Entry (view p t) t
  done : Discv5.Requirements.NodeCount.RISCV64.Completed t u events

theorem count_checked {p : Placement} {s t : Machine} {base bucket : Address} {phase : CountPhase}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (ready : PreparedState p s t)
    (pc : t.regs.get? .PC = some (base + BitVec.ofNat 64 phase.start))
    (label : t.regs.get? .x20 = some bucket)
    (platform : ∀ v, Frame p s v → v.regs.get? .x10 = some (scratchBase s) → CountEnvironment p v base) :
    let r := countValue p s bucket (phase.kind.signExtend 64)
    ∃ u trace, Replay base (continuation s) t trace u ∧ trace.length ≤ 7087 ∧ PreparedState p s u ∧
      u.regs.get? .PC = some (resumePC base phase.offset) ∧ u.regs.get? .x20 = some bucket ∧
      u.regs.get? .x10 = some (BitVec.ofNat 64 r.count) ∧
      u.regs.get? .x11 = some (Discv5.Reference.NodeCount.resultAddress (tableBase p s) r.free) ∧
      u.regs.get? .x12 = some (Discv5.Reference.NodeCount.resultAddress (tableBase p s) r.oldest) ∧
      (SafeReplay p s base t trace u ∧ PeerReplay p s base t trace u) ∧
      ∃ child events, CountCallTrace p s child u base bucket phase events ∧
        trace = countPrepareTrace base phase ++ events.map countAccess := by
  obtain ⟨v,_,prep,prepLength,frame,childPresent,loc,ra,ctx,bucketReg,kind,mem,kept,prepExact⟩ :=
    count_prepared entry ready.frame ready.present pc ready.context label ready.stack
  have linkStack := (kept .x2 (by simp)).trans ready.stack
  have child := count_entry entry frame loc ra linkStack ctx bucketReg kind (platform v frame ctx)
  obtain ⟨scratchRegion,tableRegion,_⟩ := count_child_table entry frame ctx
  obtain ⟨u,trace,run,post,bound,ret,stable,result,bodySafe,events,done,callExact⟩ :=
    count_run entry frame child loc ra linkStack (fun _ => count_data_in scratchRegion tableRegion)
  have memory := stable.memory.trans mem
  have stackOnly : StackFrame p s v := fun a denied => by rw [mem]; exact ready.stackOnly a denied
  rw [count_result entry frame stackOnly ctx bucketReg kind] at result
  have first := congrArg Prod.fst result
  have second := congrArg (fun out => out.2.1) result
  have third := congrArg (fun out => out.2.2) result
  have keep (r : Register) (fixed : r = .x2 ∨ r = .x9 ∨ r = .x18 ∨ r = .x20 ∨ r = .x26) :
      u.regs.get? r = t.regs.get? r := by
    have keeps : Discv5.Model.NodeCount.RISCV64.writable r = false := by
      rcases fixed with rfl | rfl | rfl | rfl | rfl <;> rfl
    exact (stable.registers r keeps).trans (kept r fixed)
  have map : view p u = view p t := by unfold view; rw [memory]
  have present : SavedPresence u := by
    intro j fit
    have valid : ∀ j : Fin 13, Discv5.Model.NodeCount.RISCV64.writable
        (Discv5.SetEndpoint.RISCV64.destination j.val) = false := by decide +kernel
    rw [saved_read _ j fit, stable.registers _ (valid ⟨j,fit⟩), ← saved_read _ j fit]
    exact childPresent j fit
  have stack : StackFrame p s u := fun a denied => by rw [memory]; exact ready.stackOnly a denied
  have state : PreparedState p s u :=
    ⟨post,stack,fun i fit => by rw [map]; exact ready.saved i fit,present,
      (keep .x2 (by simp)).trans ready.stack,(keep .x9 (by simp)).trans ready.enr,
      (keep .x18 (by simp)).trans ready.record,(keep .x26 (by simp)).trans ready.context,
      by rw [map]; exact ready.endpoint⟩
  have safe := prep.1.append bodySafe.1
  refine ⟨u,_,safe.replay,?_,state,ret,(keep .x20 (by simp)).trans label,first,second,third,⟨safe,prep.2.append bodySafe.2⟩,v,events,
    ⟨frame,stackOnly,ctx,bucketReg,kind,loc,ra,child,done⟩,?_⟩
  · rw [List.length_append,prepLength]
    have limit : Discv5.Requirements.NodeCount.RISCV64.bound = 7083 := by decide
    omega
  · rw [prepExact,callExact]

end Discv5.NodeAdd.RISCV64
