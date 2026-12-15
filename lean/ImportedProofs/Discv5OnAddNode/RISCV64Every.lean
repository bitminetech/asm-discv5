import ImportedProofs.Discv5OnAddNode.RISCV64Complete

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

private theorem same_step {s t u : Machine} {x y : Discv5.LogDistance.RISCV64.Site}
    (xf : (LeanRV64D.Functions.fetch ()).run s = .ok x.encoding.fetchResult s)
    (xd : x.encoding.decode.run s = .ok x.instr s)
    (xr : (retireDecoded x.encoding.width x.instr).run s = .ok true t)
    (yf : (LeanRV64D.Functions.fetch ()).run s = .ok y.encoding.fetchResult s)
    (yd : y.encoding.decode.run s = .ok y.instr s)
    (yr : (retireDecoded y.encoding.width y.instr).run s = .ok true u) : t = u := by
  have encoded := (EStateM.Result.ok.inj (xf.symm.trans yf)).1
  have same : x.encoding = y.encoding := by
    generalize x.encoding = ex at encoded ⊢
    generalize y.encoding = ey at encoded ⊢
    cases ex <;> cases ey <;> simp_all [Discv5.LogDistance.RISCV64.Encoding.fetchResult]
  rw [same] at xd xr
  rw [(EStateM.Result.ok.inj (xd.symm.trans yd)).1] at xr
  exact (EStateM.Result.ok.inj (xr.symm.trans yr)).2

private theorem node_unique {base stop : Address} {s t u : Machine} {xs ys : List Access}
    (first : NodeAdd.RISCV64.Replay base stop s xs t) (second : NodeAdd.RISCV64.Replay base stop s ys u)
    (ret : t.regs.get? .PC = some stop) (ret' : u.regs.get? .PC = some stop) : t = u ∧ xs = ys := by
  induction first generalizing u ys with
  | done =>
    cases second with
    | done => exact ⟨rfl,rfl⟩
    | next running _ _ => exact False.elim (running ret)
  | next running step _ ih =>
    cases second with
    | done => exact False.elim (running ret')
    | next _ step' tail =>
      cases step.retired.deterministic step'.retired
      cases step.event_deterministic step'
      obtain ⟨rfl,rfl⟩ := ih tail ret ret'
      exact ⟨rfl,rfl⟩

private theorem fixed_steps {base stop : Address} {s t u : Machine} {xs ys : List Access}
    (first : BodyReplay base stop s xs t) (second : BodyReplay base stop s ys u)
    (count : xs.length = ys.length) : t = u := by
  induction first generalizing u ys with
  | done => cases second <;> first | rfl | cases count
  | next site _ _ _ fetch decode retire _ ih =>
    cases second with
    | done => cases count
    | next other _ _ _ fetch' decode' retire' tail =>
      cases same_step (x := site) (y := other) fetch decode retire fetch' decode' retire'
      exact ih tail (Nat.succ.inj count)

variable {l : Layout} {p : Placement} {base : Address} {s : Machine} {linked : LinkedImage} {e : Entry l p base s linked}

/-- Verify the effects and bounds of any returning wrapper assembled from
    the actual callee executions, including either rejection path. -/
theorem Run.correct {history : History} {out : Machine} (exec : Run e history out) :
    Complete e history out := by
  cases exec with
  | oversized large path =>
    obtain ⟨ignored,t,run,live,pc,_,sp,regs,frame,_⟩ :=
      skip e.valid e.header large
    rw [fixed_steps path run rfl]
    have keep : Preserved l p s t := by
      intro addr away
      apply frame
      rintro ⟨a,hit,eq⟩
      have st : Bucket.RISCV64.stack s = l.saved := by
        rw [Bucket.RISCV64.stack,e.header.sp,Layout.saved,e.header.target]; rfl
      rw [st] at hit
      exact (away a eq).2 ((Layout.stack_partition e.valid).1.2 a hit)
    refine ⟨.oversized large run,⟨ignored _ _ _,keep⟩,⟨live,pc,sp,regs⟩,keep.confined,?_⟩
    have h := History.wrapper_bound (l := l) (s := s) (base := base) .oversized
    rw [History.steps,History.nested,Nat.add_zero,Target.stepLimit]
    exact h.trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))
  | @rejected bytes events u _ first bad path =>
    obtain ⟨ignored,t,run,live,_,pc,sp,regs,frame⟩ :=
      reject first.resumed e.valid e.header e.returnSite bad
    rw [fixed_steps path run rfl]
    have keep : Preserved l p s t := frame
    refine ⟨.rejected first bad run,⟨ignored _,keep⟩,⟨live,pc,sp,regs⟩,keep.confined,?_⟩
    refine Target.steps first.small (History.wrapper_bound (l := l) (s := s) (base := base) (.rejected bytes events))
      first.bound (Nat.zero_le _) ?_
    rw [History.steps,History.nested,first.copyCount,Nat.add_zero,Nat.add_assoc]
  | @routed bytes events u b r last seen _ first zero branch call _ actual final =>
    obtain ⟨entry,w,nodes,t,child,count,result,restore,live,mem,pc,value,sp,regs,frame⟩ :=
      call.route e.valid e.header e.returnSite
    obtain ⟨rfl,rfl⟩ := node_unique actual.1 child.1 actual.2 child.2
    rw [fixed_steps final restore rfl]
    refine ⟨.routed first zero branch call entry child restore,
      ⟨u,b,r,last,⟨first⟩,zero,branch,call,entry,child,result,restore,mem,value⟩,⟨live,pc,sp,regs⟩,frame,?_⟩
    refine Target.steps first.small (History.wrapper_bound (l := l) (s := s) (base := base) (.routed bytes events seen))
      first.bound count ?_
    simp only [History.steps,History.nested,first.copyCount,Nat.add_assoc,Nat.le_refl]

end Discv5.OnAddNode.RISCV64
