import ImportedProofs.Secp256k1PointAdd.RISCV64.PublicFragment

namespace Discv5.Imported.Secp256k1PointAdd.RISCV64

open Secp256k1PointDouble (Point FieldElement prime montgomeryPoint montgomeryDecode
  prime_positive prime_le_radix residue_reduced b3_reduced b3_decodes montgomery_residue Valid)

set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

open Crypto.RISCV64 (Addr CPU)
open ARM64 (SlotMap runPlan initialMap plan_values)

private theorem stage_public {base : Addr} {left right : Invocation base} {s t : CPU}
    {stage : Stage} {offset : Nat} (hit : (stage, offset) ∈ stageSites)
    (sState : BodyState left s (base + BitVec.ofNat 64 (offset - 8)))
    (tState : BodyState right t (base + BitVec.ofNat 64 (offset - 8)))
    (agreed : SamePublic left.cpu right.cpu) :
    stageTrace stage offset s = stageTrace stage offset t := by
  have sp : s.reg 2 = t.reg 2 := by rw [sState.pointers.stack, tState.pointers.stack, agreed.stack]
  have b3Addr : s.reg 26 = t.reg 26 := sState.pointers.b3.trans tState.pointers.b3.symm
  have modAddr : s.reg 27 = t.reg 27 := sState.pointers.modulus.trans tState.pointers.modulus.symm
  have front := call_public hit (sState.pc.trans tState.pc.symm) sp b3Addr modAddr
  have sc := called hit sState.pc
  have tc := called hit tState.pc
  have operand (op : Operand) : operandPointer s op = operandPointer t op := by
    cases op <;> simp only [operandPointer, sp, b3Addr]
  have ops : Crypto.P256.ModAdd.RISCV64.SameAddresses (callee stage offset s) (callee stage offset t) := by
    refine ⟨sc.pc.trans tc.pc.symm, sc.left.trans ((operand _).trans tc.left.symm),
      sc.right.trans ((operand _).trans tc.right.symm), sc.modulus.trans (modAddr.trans tc.modulus.symm),
      ?_, sc.link.trans tc.link.symm, ?_⟩
    · change (callee stage offset s).reg 10 = (callee stage offset t).reg 10
      rw [sc.output, tc.output, sp]
    · change (callee stage offset s).reg 2 = (callee stage offset t).reg 2
      rw [sc.retained 2 (by decide) (by decide) (by decide) (by decide) (by decide),
        tc.retained 2 (by decide) (by decide) (by decide) (by decide) (by decide), sp]
  unfold stageTrace
  rw [front, child_public stage.operation ops]

private theorem sites_public {base : Addr} {left right : Invocation base} (agreed : SamePublic left.cpu right.cpu)
    (sites : List (Stage × Nat)) (included : ∀ i ∈ sites, i ∈ stageSites)
    {s t : CPU} {start stop : Nat} (threaded : threads start stop sites = true)
    (sState : BodyState left s (base + BitVec.ofNat 64 start))
    (tState : BodyState right t (base + BitVec.ofNat 64 start))
    {ms mt ns nt : SlotMap}
    (sv : LocalView left.cpu s.mem ms) (tv : LocalView right.cpu t.mem mt)
    (sPlan : runPlan ms (sites.map Prod.fst) = some ns)
    (tPlan : runPlan mt (sites.map Prod.fst) = some nt) :
    siteTrace sites s = siteTrace sites t := by
  induction sites generalizing s t start ms mt with
  | nil => rfl
  | cons hd tail ih =>
    obtain ⟨stage, offset⟩ := hd
    simp only [threads, Bool.and_eq_true, beq_iff_eq] at threaded
    obtain ⟨rfl, later⟩ := threaded
    change (ARM64.applyMap ms stage).bind (fun v => runPlan v (tail.map Prod.fst)) = some ns at sPlan
    change (ARM64.applyMap mt stage).bind (fun v => runPlan v (tail.map Prod.fst)) = some nt at tPlan
    obtain ⟨sMap, sStep, sTail⟩ := Option.bind_eq_some_iff.mp sPlan
    obtain ⟨tMap, tStep, tTail⟩ := Option.bind_eq_some_iff.mp tPlan
    have hit := included _ List.mem_cons_self
    obtain ⟨_, su, sx, _⟩ := stage_step hit sState sv sStep
    obtain ⟨_, tu, tx, _⟩ := stage_step hit tState tv tStep
    have tailTrace := ih (fun i h => included i (List.mem_cons_of_mem _ h)) later su tu sx tx sTail tTail
    simp only [siteTrace, stage_public hit sState tState agreed, tailTrace]

attribute [local irreducible] runSites enteredAt

theorem public_trace {base : Addr} {left right : Invocation base}
    (agreed : SamePublic left.cpu right.cpu) : trace left.cpu = trace right.cpu := by
  have entryL := entry_state left
  have entryR := entry_state right
  obtain ⟨lMap, lPlan, _⟩ := plan_values (pointAt left.cpu.mem (source left.cpu .first).base)
    (pointAt left.cpu.mem (source left.cpu .second).base)
  obtain ⟨rMap, rPlan, _⟩ := plan_values (pointAt right.cpu.mem (source right.cpu .first).base)
    (pointAt right.cpu.mem (source right.cpu .second).base)
  rw [← stage_order] at lPlan rPlan
  obtain ⟨_, _, lState, _, _⟩ := run_body left stageSites (fun _ h => h) complete_sites entryL.1 entryL.2 lPlan
  obtain ⟨_, _, rState, _, _⟩ := run_body right stageSites (fun _ h => h) complete_sites entryR.1 entryR.2 rPlan
  have body := sites_public agreed stageSites (fun _ h => h) complete_sites
    entryL.1 entryR.1 entryL.2 entryR.2 lPlan rPlan
  have sp : (runSites stageSites (enteredAt left.cpu)).reg 2 = (runSites stageSites (enteredAt right.cpu)).reg 2 := by
    rw [lState.pointers.stack, rState.pointers.stack, agreed.stack]
  have dest : (runSites stageSites (enteredAt left.cpu)).reg 9 = (runSites stageSites (enteredAt right.cpu)).reg 9 := by
    rw [lState.pointers.output, rState.pointers.output]
    exact agreed.output
  have last := leave_public (lState.pc.trans rState.pc.symm) sp dest
  simp only [trace, entry_public agreed, body, last]

end Discv5.Imported.Secp256k1PointAdd.RISCV64
