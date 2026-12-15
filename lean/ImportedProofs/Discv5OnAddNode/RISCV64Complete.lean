import ImportedProofs.Discv5OnAddNode.RISCV64History

namespace Discv5.OnAddNode.RISCV64
open Discv5.Baseline
open LeanRV64D Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view Access OrdinaryWordWrite savedGpr)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.ENRDecode.RISCV64 (Lane LinkedImage Finished Trace decoderBound)
open Crypto.RISCV64 (CPU)
open Discv5.ENRDecode (decompressKey verifySignature)

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

variable {l : Layout} {p : Placement} {base : Address} {s : Machine} {linked : LinkedImage} {e : Entry l p base s linked}

/-- A single terminating run witnesses the native call chain, exact table
    result, ABI preservation and the frame, with all callee steps charged. -/
structure Complete (e : Entry l p base s linked) (history : History) (t : Machine) : Prop where
  run : Run e history t
  result : Matches e history t
  abi : Returned p s t
  frame : Confined l p s t
  bounded : history.steps l s base ≤ Target.riscv64.stepLimit (decoderBound linked)

private theorem short (e : Entry l p base s linked) (large : 300 < l.wire.size) :
    ∃ t, Complete e .oversized t := by
  obtain ⟨ignored,t,run,live,pc,_,sp,regs,frame,_⟩ :=
    skip e.valid e.header large
  have keep : Preserved l p s t := by
    intro addr away
    apply frame
    rintro ⟨a,hit,eq⟩
    have st : Bucket.RISCV64.stack s = l.saved := by
      rw [Bucket.RISCV64.stack,e.header.sp,Layout.saved,e.header.target]; rfl
    rw [st] at hit
    exact (away a eq).2 ((Layout.stack_partition e.valid).1.2 a hit)
  refine ⟨t,.oversized large run,⟨ignored _ _ _,keep⟩,⟨live,pc,sp,regs⟩,keep.confined,?_⟩
  have h := History.wrapper_bound (l := l) (s := s) (base := base) .oversized
  rw [History.steps,History.nested,Nat.add_zero,Target.stepLimit]
  exact h.trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))

variable {bytes : List Copy.RISCV64.Access} {events : Trace} {u : Machine}

private theorem drop_record (first : Front e bytes events u) (bad : ¬(u.regs.get? .x10 = some 0#64)) :
    ∃ t, Complete e (.rejected bytes events) t := by
  obtain ⟨ignored,t,run,live,_,pc,sp,regs,frame⟩ :=
    reject first.resumed e.valid e.header e.returnSite bad
  have keep : Preserved l p s t := frame
  refine ⟨t,.rejected first bad run,⟨ignored _,keep⟩,⟨live,pc,sp,regs⟩,keep.confined,?_⟩
  refine Target.steps first.small (History.wrapper_bound (l := l) (s := s) (base := base) (.rejected bytes events))
    first.bound (Nat.zero_le _) ?_
  rw [History.steps,History.nested,first.copyCount,Nat.add_zero,Nat.add_assoc]

private theorem route_record (first : Front e bytes events u) (zero : u.regs.get? .x10 = some 0#64) :
    ∃ nodes t, Complete e (.routed bytes events nodes) t := by
  obtain ⟨r,b,branch,call⟩ := admit first.resumed first.done e.valid e.header e.returnSite e.node zero
  obtain ⟨entry,w,nodes,t,child,count,result,restore,live,mem,pc,value,sp,regs,frame⟩ :=
    call.route e.valid e.header e.returnSite
  refine ⟨nodes,t,.routed first zero branch call entry child restore,
    ⟨u,b,r,w,⟨first⟩,zero,branch,call,entry,child,result,restore,mem,value⟩,⟨live,pc,sp,regs⟩,frame,?_⟩
  refine Target.steps first.small (History.wrapper_bound (l := l) (s := s) (base := base) (.routed bytes events nodes))
    first.bound count ?_
  simp only [History.steps,History.nested,first.copyCount,Nat.add_assoc,Nat.le_refl]

def History.decoder : History → Option Trace
  | .oversized => none
  | .rejected _ tr | .routed _ tr _ => some tr

theorem finish_front (first : Front e bytes events u) :
    ∃ history t, Complete e history t ∧ history.decoder = some events := by
  by_cases ok : u.regs.get? .x10 = some 0#64
  · obtain ⟨nodes,t,run⟩ := route_record first ok
    exact ⟨_,t,run,rfl⟩
  · obtain ⟨t,run⟩ := drop_record first ok
    exact ⟨_,t,run,rfl⟩

theorem complete (e : Entry l p base s linked) : ∃ history t, Complete e history t := by
  rcases lt_or_ge 300 l.wire.size with large | small
  · exact ⟨.oversized,short e large⟩
  obtain ⟨bytes,events,u,⟨first⟩⟩ := front e small
  obtain ⟨history,t,run,_⟩ := finish_front first
  exact ⟨history,t,run⟩

end Discv5.OnAddNode.RISCV64
