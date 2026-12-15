import ImportedProofs.Discv5OnAddNode.X86_64Complete

namespace Discv5.OnAddNode.X86_64
open Discv5.Baseline
open X86
open Discv5.NodeAdd.X86_64 (Access continuation Grants Readable Writable Executable Nonvolatile)
open Crypto.X86_64 (platformState)
open Discv5.ENRDecode.X86_64 (LinkLayout Invocation SerialResult Observation instructionBudget)
open Discv5.ENRDecode (decompressKey verifySignature)

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000


private theorem fixed_steps {base stop : Address} {s t u : Cpu} {xs ys : List Access}
    (first : Replay base stop s xs t) (second : Replay base stop s ys u)
    (count : xs.length = ys.length) : t = u := by
  induction first generalizing u ys with
  | done => cases second <;> first | rfl | cases count
  | next _ _ fetch _ ih =>
    cases second with
    | done => cases count
    | next _ _ fetch' tail =>
      cases Option.some.inj (fetch.symm.trans fetch')
      exact ih tail (Nat.succ.inj count)

variable {l : Layout} {s : Cpu} {mode : LinkLayout} {e : Entry l s mode}

/-- Verify the effects and bounds of any returning wrapper assembled from
    the actual callee executions, including either rejection path. -/
theorem Run.correct {history : History} {out : Cpu} (exec : Run e history out) :
    Complete e history out := by
  cases exec with
  | oversized large path =>
    obtain ⟨ignored,t,run,pc,sp,live,_,regs,platform,frame,_⟩ :=
      skip e.valid e.header large
    rw [fixed_steps path run rfl]
    have keep : Preserved l s t := by
      exact fun a _ k => frame a (fun hit => k ((Layout.stack_partition e.valid).1.2 a hit))
    refine ⟨.oversized large run,⟨ignored _ _ _,keep⟩,⟨pc,sp,live,regs,platform_of_node platform⟩,keep.confined,?_⟩
    have h := History.wrapper_bound (l := l) (s := s) .oversized
    rw [History.steps,History.nested,Nat.add_zero,Target.stepLimit]
    exact h.trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
  | @rejected bytes events u _ first bad path =>
    obtain ⟨ignored,t,run,pc,sp,live,_,regs,platform,frame⟩ :=
      reject first.resumed e.valid e.header e.returnSite bad
    rw [fixed_steps path run rfl]
    have keep : Preserved l s t := frame
    refine ⟨.rejected first bad run,⟨ignored _,keep⟩,⟨pc,sp,live,regs,platform⟩,keep.confined,?_⟩
    refine Target.steps first.small (History.wrapper_bound (l := l) (s := s) (.rejected bytes events))
      first.done.bounded (Nat.zero_le _) ?_
    rw [History.steps,History.nested,first.copyCount,Nat.add_zero,Nat.add_assoc]
  | @routed bytes events u b r last seen _ first zero branch call _ actual final =>
    obtain ⟨entry,w,nodes,t,child,count,result,restore,pc,sp,live,mem,value,regs,platform,frame⟩ :=
      call.route e.valid e.header e.returnSite
    obtain ⟨rfl,rfl⟩ := NodeAdd.X86_64.Replay.completed_unique actual.1 child.1 actual.2 child.2
    rw [fixed_steps final restore rfl]
    refine ⟨.routed first zero branch call entry child restore,
      ⟨u,b,r,last,⟨first⟩,zero,branch,call,entry,child,result,restore,mem,value⟩,⟨pc,sp,live,regs,platform⟩,frame,?_⟩
    refine Target.steps first.small (History.wrapper_bound (l := l) (s := s) (.routed bytes events seen))
      first.done.bounded count ?_
    simp only [History.steps,History.nested,first.copyCount,Nat.add_assoc,Nat.le_refl]

end Discv5.OnAddNode.X86_64
