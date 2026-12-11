import ImportedProofs.Discv5RandomRISCV64.PublicLocal

namespace Discv5.Random.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (publicSHAObserve public_sha)

set_option maxRecDepth 18000
set_option maxHeartbeats 2400000

attribute [local irreducible] staged message publicSHAObserve

structure SameLoopPublic (s t : CPU) : Prop where
  stack : s.reg 2 = t.reg 2
  state : s.reg 9 = t.reg 9
  cursor : s.reg 18 = t.reg 18
  length : remaining s = remaining t

theorem SameLoopPublic.advance {linked : LinkedImage} {s t u v : CPU}
    (h : SameLoopPublic s t) (a : RoundEffect linked s u) (b : RoundEffect linked t v) :
    SameLoopPublic u v := by
  have n : portion s = portion t := congrArg (fun n => min n 32) h.length
  exact ⟨a.stack.trans (h.stack.trans b.stack.symm),
    a.state.trans (h.state.trans b.state.symm),by rw [a.cursor,b.cursor,h.cursor,n],
    by rw [a.remainder,b.remainder,h.length,n]⟩

theorem prepareData {linked : LinkedImage} (s : CPU) :
    Discv5.Reseed.RISCV64.dataTrace
      (([guard] ++ prepareBlock linked).filterMap projectedInstruction) s =
    prepareAccesses (guardState s) := by
  change Discv5.Reseed.RISCV64.dataTrace
    ((prepareBlock linked).filterMap projectedInstruction) (guardState s) = _
  exact prepare_accesses _ _

theorem shaObservation_public {linked : LinkedImage} {s t : CPU}
    (stack : s.reg 2 = t.reg 2)
    (a : CallerEntry (shaAddress linked) (shaEntered linked s) (message s) 64)
    (b : CallerEntry (shaAddress linked) (shaEntered linked t) (message t) 64) :
    publicSHAObserve (shaEntered linked s) 40 = publicSHAObserve (shaEntered linked t) 40 := by
  have input : (shaEntered linked s).reg 10 = (shaEntered linked t).reg 10 := by rw [sha_input,sha_input,stack]
  have output : (shaEntered linked s).reg 11 = (shaEntered linked t).reg 11 := by rw [sha_output,sha_output,stack]
  have link (u : CPU) : (shaEntered linked u).reg 1 = resumePC linked .sha := by
    change ((staged linked u).put 1 (resumePC linked .sha)).reg 1 = _
    exact reg_put _ _ _ _
  have regs : PublicAgreement (publicRegs entryPublicRegs) (shaEntered linked s) (shaEntered linked t) := by
    refine ⟨a.pc.trans b.pc.symm,?_⟩
    intro r found
    have casesOf : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 10 ∨ r = 11 := by
      simpa [publicRegs,entryPublicRegs] using found
    rcases casesOf with rfl | rfl | rfl | rfl | rfl
    · simp [CPU.reg]
    · rw [link,link]
    · rw [sha_stack,sha_stack,stack]
    · exact input
    · exact output
  have same : SamePublicCall (shaEntered linked s) (shaEntered linked t) (message s) (message t) := by
    refine ⟨regs,(message_size _).trans (message_size _).symm,?_⟩
    unfold inputPayload
    rw [a.offsetValue,b.offsetValue,input]
    simp only [message]
  have result := public_sha a b same
  simpa only [message_size] using result

theorem clamp_same {s t : CPU} (eq : s.reg 19 = t.reg 19) : clampSites s = clampSites t := by
  have fixed : s.reg 19#5 = t.reg 19#5 := eq
  simp only [clampSites,fixed]

theorem BlockRun.public {layout₁ ordinary₁ p₁ layout₂ ordinary₂ p₂ linked s t leftPlan rightPlan
    before₁ before₂ after₁ after₂ u v a b}
    (left : BlockRun layout₁ ordinary₁ p₁ linked s leftPlan before₁ a u after₁)
    (right : BlockRun layout₂ ordinary₂ p₂ linked t rightPlan before₂ b v after₂)
    (h : SameLoopPublic s t) : a = b := by
  have lengths : s.reg 19 = t.reg 19 := BitVec.eq_of_toNat_eq h.length
  have sizes : portion s = portion t := congrArg (fun n => min n 32) h.length
  have stack : (guardState s).reg 2 = (guardState t).reg 2 := by rw [guard_reg,guard_reg,h.stack]
  have state : (guardState s).reg 9 = (guardState t).reg 9 := by rw [guard_reg,guard_reg,h.state]
  cases left with
  | intro _ logical₁ entry₁ _ _ result₁ _ clamp₁ _ args₁ _ _ _ copy₁ _ resume₁ _ =>
    cases right with
    | intro _ logical₂ entry₂ _ _ result₂ _ clamp₂ _ args₂ _ _ _ copy₂ _ resume₂ _ =>
      have prep : wrapperObservations s ([guard] ++ prepareBlock linked) =
          wrapperObservations t ([guard] ++ prepareBlock linked) := by
        rw [logical₁.observations,logical₂.observations,prepareData,prepareData]
        simp only [prepareAccesses,stack,state]
      have sha := shaObservation_public stack entry₁ entry₂
      have clamp := (clamp₁.observations_no_data (clamp_no_data _)).trans
        (Eq.trans ?_ (clamp₂.observations_no_data (clamp_no_data _)).symm)
      · have args := (args₁.observations_no_data (args_no_data _)).trans
          (args₂.observations_no_data (args_no_data _)).symm
        have copy := copy₁.trans (Eq.trans (by rw [sizes,h.cursor,h.stack]) copy₂.symm)
        have resume := (resume₁.observations_no_data resume_no_data).trans
          (resume₂.observations_no_data resume_no_data).symm
        simp only [prep,sha,clamp,args,copy,resume]
      · have count₁ := (sha_saved result₁).2.2.2.2.trans (guard_reg s 19)
        have count₂ := (sha_saved result₂).2.2.2.2.trans (guard_reg t 19)
        have eq := count₁.trans (lengths.trans count₂.symm)
        apply congrArg (fun sites => observedFromData (wrappedAddress linked) sites [])
        exact clamp_same eq

end Discv5.Random.RISCV64
