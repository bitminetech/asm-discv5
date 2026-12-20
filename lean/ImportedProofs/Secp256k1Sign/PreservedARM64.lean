import ImportedProofs.Secp256k1Sign.ObservedARM64

namespace Discv5.IDSign.ARM64
open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (Authority)
open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (FinishPlatform)
open Crypto.P256.ModPow.ARM64 (SystemFrame)
open Crypto.Secp256k1.Sign.ARM64 (borrowScope)
open Discv5.IDVerify.ARM64 (leave wrapper_platform exit_effect)

set_option maxRecDepth 30000
set_option maxHeartbeats 4800000
attribute [local irreducible] IDSign.reference Crypto.Secp256k1.Sign.reference

variable {layout : LinkLayout} {s t : State} {a : Authority}

theorem system_platform (h : SystemFrame s t) : FinishPlatform s t := by
  refine ⟨h.regs _ rfl, ?_, h.fpsr, h.threadPointer⟩
  intro r _ _
  simp only [State.readVReg128, h.vectors]

theorem invoke_platform (layout : LinkLayout) (s : State) : FinishPlatform s (invoke layout s) := by
  have body := wrapper_platform s arguments (by decide +kernel)
  unfold invoke
  rw [Crypto.Poly1305.ARM64.run_append]
  have link : ∀ t : State, FinishPlatform t
      (runDecoded [.bl (BitVec.ofInt 64 (signOffset layout - 0x88))] t) :=
    fun _ => ⟨rfl, fun _ _ _ => rfl, rfl, rfl⟩
  exact (link _).trans (system_platform body)

theorem exit_platform (s : State) : FinishPlatform s (doneState (translate s)) := by
  have status : FinishPlatform s (translate s) := by
    unfold translate
    rw [branch]
    by_cases h : s.readReg64 .x0 = 4#64
    · simp only [if_pos h, IDVerify.ARM64.status_effect]
      exact ⟨rfl,fun _ _ _ => rfl,rfl,rfl⟩
    · simp only [if_neg h]
      exact ⟨rfl,fun _ _ _ => rfl,rfl,rfl⟩
  exact (system_platform (wrapper_platform (translate s) leave (by decide +kernel))).trans status

structure PreservedCaller (layout : LinkLayout) (s t : State) : Prop where
  platform : FinishPlatform s t
  outside : ∀ p, (callScope layout s).protected p → ¬ (callScope layout s).exclusive p →
    t.mem.cells p = s.mem.cells p

theorem PreservedCaller.transfer {u : State} (h : PreservedCaller layout s t)
    (cpu : CPUProjection t = CPUProjection u)
    (mem : SameCellsOn (callScope layout s).protected t.mem u.mem) : PreservedCaller layout s u :=
  ⟨⟨(congrArg (fun q : State => q.readReg64 (.gpr 18#5)) cpu).symm.trans h.platform.x18,
    fun r lo hi => (congrArg (fun q : State => q.readVReg128 r) cpu).symm.trans (h.platform.vectors r lo hi),
    (congrArg State.fpsr cpu).symm.trans h.platform.fpsr,
    (congrArg State.tpidrEl0 cpu).symm.trans h.platform.tls⟩,
    fun p seen off => (mem p seen).symm.trans (h.outside p seen off)⟩

variable {env : Peers layout s} {tick fpcr before prior actual middle out}
  {c : Nested false .linux (signAddress s.pc layout)}

theorem Entered.preserved (h : Entered layout s a fpcr env tick before prior actual c)
    (r : Resources layout s a)
    (run : Scheduled c env (tick + before.length) actual middle out) :
    PreservedCaller layout s (doneState (translate out)) := by
  have site := h.hash.site r.entry h.call.dispatches
  have frame := run.frame (h.call.saved_frame r.entry h.hash) site.visible
  have issue : FinishPlatform prior c.cpu := by rw [h.call.call]; exact invoke_platform _ _
  refine ⟨(exit_platform out).trans (run.2.1.platform.trans
    (issue.trans (system_platform h.hash.platform))),?_⟩
  intro p seen off
  have outside : ¬ (stack s).Contains p := fun hit => off (.inl hit)
  unfold doneState
  rw [(exit_effect _ frame.access).memory,(status_effect out).2.2.1]
  refine (run.2.2.1 p seen ?_).trans (site.outside p outside)
  rintro (hit | hit)
  · rw [site.private_window] at hit
    exact outside (regionSlice_inside _ 0 2032 r.entry.stackGrant.valid
      (by change 0 + 2032 ≤ 2320; decide) p hit)
  · rw [site.output_eq] at hit
    exact off (.inr hit)

theorem Entered.complete (h : Entered layout s a fpcr env tick before prior actual c)
    (r : Resources layout s a)
    (run : Scheduled c env (tick + before.length) actual middle out) :
    ∃ after final, Execution layout s a env tick before middle after actual out final ∧
      Returned s final (out.readReg64 .x0) ∧ PreservedCaller layout s final := by
  obtain ⟨after,tail,bound,grants⟩ := run.suffix h.call r.entry h.hash r.apart
  have done := run.returned h.call r.entry h.hash
  obtain ⟨final,ret,cpu,mem⟩ := tail.scheduled_for (wrapper_eval _ _) done.live grants env
    (tick + before.length + middle.length) out rfl (fun _ _ => rfl)
  refine ⟨after,final,⟨h.run, ?_,ret,?_,?_⟩,done.transfer r.entry cpu mem,
    (h.preserved r run).transfer cpu mem⟩
  · rw [← h.authority]; exact run.1
  · rw [List.length_append,List.length_append]
    exact Nat.add_le_add (Nat.add_le_add h.bounded run.2.2.2.1) bound
  · intro e he
    simp only [List.mem_append] at he
    exact he.elim (fun member => member.elim (fun hit => prefix_access (h.safe e hit)) (run.2.2.2.2 e)) (grants e)

theorem Resources.complete (r : Resources layout s a) (fpcr : BitVec 32)
    (env : Peers layout s) (tick : Nat) :
    ∃ before middle after actual out final,
      Execution layout s a env tick before middle after actual out final ∧
      Returned s final (out.readReg64 .x0) ∧ PreservedCaller layout s final := by
  obtain ⟨before,prior,actual,c,one⟩ := r.enter fpcr env tick
  obtain ⟨out,_,middle,ra,_,_⟩ := shared_schedule one.call one.call one.loan one.loan
    (tick + before.length) (tick + before.length) env env one.cpu one.memory one.cpu one.memory
    rfl rfl rfl rfl rfl rfl
  obtain ⟨after,final,path,done,kept⟩ := one.complete r ra
  exact ⟨before,middle,after,actual,out,final,path,done,kept⟩

end Discv5.IDSign.ARM64
