import ImportedProofs.Discv5OnAddNode.ARM64History

namespace Discv5.OnAddNode.ARM64
open Discv5.Baseline
open Arm64 Crypto.ARM64.Imported
open Discv5.Bucket.ARM64 (Access continuation)
open Discv5.ENRDecode.ARM64 (Invocation ScheduledResult instructionCeiling)
open Discv5.Hash.ARM64 (stationary)
open Discv5.ENRDecode (decompressKey verifySignature)

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

variable {l : Layout} {s : State} {images : Binding} {e : Entry l s images}

/-- A single terminating run witnesses the native call chain, exact table
    result, ABI preservation and the frame, with all callee steps charged. -/
structure Complete (e : Entry l s images) (history : History) (t : State) : Prop where
  run : Run e history t
  result : Matches e history t
  abi : Returned s t
  frame : Confined l s t
  bounded : history.steps l s ≤ Target.arm64.stepLimit instructionCeiling

private theorem short (e : Entry l s images) (large : 300 < l.wire.size) :
    ∃ t, Complete e .oversized t := by
  obtain ⟨ignored,t,run,pc,sp,live,_,regs,x18,platform,frame,perm,_⟩ :=
    skip e.valid e.header large
  have keep : Preserved l s t := by
    exact fun a _ k => frame a (fun hit => k ((Layout.stack_partition e.valid).1.2 a hit))
  refine ⟨t,.oversized large run,⟨ignored _ _ _,keep⟩,⟨pc,sp,live,regs,x18,platform,perm⟩,keep.confined,?_⟩
  have h := History.wrapper_bound (l := l) (s := s) .oversized
  rw [History.steps,History.nested,Nat.add_zero,Target.stepLimit]
  exact h.trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))

variable {bytes : List Copy.ARM64.Observation} {events : List InstructionObservation} {u : State}

private theorem drop_record (first : Front e bytes events u) (bad : ¬(u.readReg64 .x0 = 0#64)) :
    ∃ t, Complete e (.rejected bytes events) t := by
  obtain ⟨ignored,t,run,pc,sp,live,_,regs,x18,platform,frame,perm⟩ :=
    reject first.resumed e.valid e.header e.returnSite bad
  have keep : Preserved l s t := frame
  refine ⟨t,.rejected first bad run,⟨ignored _,keep⟩,⟨pc,sp,live,regs,x18,platform,perm⟩,keep.confined,?_⟩
  refine Target.steps first.small (History.wrapper_bound (l := l) (s := s) (.rejected bytes events))
    first.done.bounded (Nat.zero_le _) ?_
  rw [History.steps,History.nested,first.copyCount,Nat.add_zero,Nat.add_assoc]

private theorem route_record (first : Front e bytes events u) (zero : u.readReg64 .x0 = 0#64) :
    ∃ nodes t, Complete e (.routed bytes events nodes) t := by
  obtain ⟨r,b,branch,call⟩ := admit first.resumed e.valid e.header e.returnSite e.node zero
  obtain ⟨entry,w,nodes,t,child,count,result,restore,pc,sp,live,mem,value,regs,x18,platform,frame,perm⟩ :=
    call.route e.valid e.header e.returnSite
  refine ⟨nodes,t,.routed first zero branch call entry child restore,
    ⟨u,b,r,w,⟨first⟩,zero,branch,call,entry,child,result,restore,mem,value⟩,⟨pc,sp,live,regs,x18,platform,perm⟩,frame,?_⟩
  refine Target.steps first.small (History.wrapper_bound (l := l) (s := s) (.routed bytes events nodes))
    first.done.bounded count ?_
  simp only [History.steps,History.nested,first.copyCount,Nat.add_assoc,Nat.le_refl]

theorem complete (e : Entry l s images) : ∃ history t, Complete e history t := by
  rcases lt_or_ge 300 l.wire.size with large | small
  · exact ⟨.oversized,short e large⟩
  obtain ⟨bytes,events,u,⟨first⟩⟩ := front e small
  by_cases ok : u.readReg64 .x0 = 0#64
  · obtain ⟨nodes,t,run⟩ := route_record first ok
    exact ⟨_,t,run⟩
  · exact ⟨_,drop_record first ok⟩

end Discv5.OnAddNode.ARM64
