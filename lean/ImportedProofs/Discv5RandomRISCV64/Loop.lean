import ImportedProofs.Discv5RandomRISCV64.LoopEffect

namespace Discv5.Random.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Copy.RISCV64 (Placement)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Reseed.RISCV64 (TranslatedMemory PeerWrite PeerPlatform VirtualState SamePermission NativeEffects
  sameExec KeepsEager fetchGranules nativeCopyObservation)

set_option maxRecDepth 18000
set_option maxHeartbeats 2600000

def BlockObservation.events (linked : LinkedImage) (trace : BlockObservation) : List Access :=
  trace.prepare ++ fetchGranules (wrappedAddress linked + 94#64) 4 ++ trace.sha ++
    trace.clamp ++ fetchGranules (wrappedAddress linked + 108#64) 4 ++ trace.args ++
    fetchGranules (wrappedAddress linked + 116#64) 4 ++ trace.copy.flatMap nativeCopyObservation ++ trace.resume

inductive LoopRun (layout : TranslatedMemory) (ordinary : Addr → Prop) (p : Placement)
    (linked : LinkedImage) :
    CPU → RegisterMachine → List (Option (PeerWrite layout ordinary)) → List Access → CPU → RegisterMachine → Prop where
  | zero {s before after peer} (empty : remaining s = 0)
      (guardRun : ScheduledLocal layout ordinary linked (wrappedAddress linked) before [peer]
        [guard] (wrapperObservations s [guard]) after) :
      LoopRun layout ordinary p linked s before [peer] (wrapperObservations s [guard]) (guardState s) after
  | more {s mid out before middle after plan history trace observed} (positive : 0 < remaining s)
      (round : BlockRun layout ordinary p linked s plan before trace mid middle)
      (effect : RoundEffect linked s mid)
      (rest : LoopRun layout ordinary p linked mid middle history observed out after) :
      LoopRun layout ordinary p linked s before (plan.peers ++ history) (trace.events linked ++ observed) out after

structure LoopAdmission (layout : TranslatedMemory) (ordinary : Addr → Prop) (p : Placement)
    (linked : LinkedImage) (initial start : CPU) (entered : RegisterMachine) : Prop where
  wrapper : (wrapperRegion linked).Disjoint (wholeFrame start)
  wrapperState : (wrapperRegion linked).Disjoint (stateRegion start)
  wrapperOutput : (wrapperRegion linked).Disjoint (outputRegion start)
  block : ∀ s, BlockRegions s → s.reg 2 = start.reg 2 → s.reg 9 = start.reg 9 →
    (∀ a, (outputRegion s).Contains a → (outputRegion start).Contains a) →
    (∀ a, ¬ (wholeFrame start).Contains a → ¬ (counterRegion start).Contains a →
      ¬ (outputRegion start).Contains a → s.mem.read8 a = start.mem.read8 a) →
    s.pc = wrappedAddress linked + 34#64 → WrapperLoaded linked (wrappedAddress linked) s.mem →
    s.mem.canExec (wrappedAddress linked) 156 = true → SamePermission initial s → KeepsEager start.mem s.mem →
    s.reg 19 ≠ 0#64 → LiveBlock layout ordinary p linked s initial entered

theorem run_loop {layout : TranslatedMemory} {ordinary : Addr → Prop} {p : Placement}
    {linked : LinkedImage} {initial start : CPU} {entered : RegisterMachine}
    (admission : LoopAdmission layout ordinary p linked initial start entered)
    (platform : PeerPlatform layout ordinary entered initial)
    (s : CPU) (machine : RegisterMachine)
    (regions : BlockRegions s) (stack : s.reg 2 = start.reg 2) (state : s.reg 9 = start.reg 9)
    (inside : ∀ a, (outputRegion s).Contains a → (outputRegion start).Contains a)
    (preserved : ∀ a, ¬ (wholeFrame start).Contains a → ¬ (counterRegion start).Contains a →
      ¬ (outputRegion start).Contains a → s.mem.read8 a = start.mem.read8 a)
    (pc : s.pc = wrappedAddress linked + 34#64) (loaded : WrapperLoaded linked (wrappedAddress linked) s.mem)
    (executable : s.mem.canExec (wrappedAddress linked) 156 = true)
    (ready : SystemRegistersAgree entered machine) (permission : SamePermission initial s)
    (eager : KeepsEager start.mem s.mem)
    (metadata : RAMFrame ordinary entered machine) (view : VirtualState layout machine s)
    (peers : List (Option (PeerWrite layout ordinary))) (length : peers.length = loopBudget (remaining s)) :
    ∃ final out trace, LoopRun layout ordinary p linked s machine peers trace out final ∧
      LoopEffect linked s out ∧ VirtualState layout final out ∧ SystemRegistersAgree machine final ∧
      RAMFrame ordinary machine final ∧ NativeEffects machine final ∧ SamePermission s out ∧ KeepsEager s.mem out.mem ∧
      ScheduledSegment layout ordinary linked machine peers final ∧ FixedPointers s out := by
  generalize count : remaining s = n
  induction n using Nat.strong_induction_on generalizing s machine peers with
  | h n ih =>
    by_cases empty : s.reg 19 = 0#64
    · have zero : remaining s = 0 := congrArg BitVec.toNat empty
      have single : peers.length = 1 := by rw [zero,budget_empty] at length; exact length
      obtain ⟨peer,rfl⟩ := one_element single
      obtain ⟨logical,after,_,mem⟩ := guard_stage pc (wrapped_fits linked) (wrapped_aligned linked)
        loaded executable
      rw [if_pos empty] at after
      obtain ⟨final,path,endView,endSystem,endRAM⟩ := logical.scheduled platform view ready permission
        metadata [peer] rfl
      exact ⟨final,guardState s,_,.zero zero path,.zero after zero,endView,endSystem,endRAM,
        path.effects,(fun a => by rw [mem]),by rw [mem]; exact fun _ h => h, .wrapper path,
        ⟨guard_reg s 3,guard_reg s 4⟩⟩
    · have positive : 0 < remaining s := by
        by_contra h
        apply empty
        exact BitVec.eq_of_toNat_eq (by change remaining s = 0; omega)
      have split : peers.length = blockBudget (remaining s) + loopBudget (remaining s - portion s) := by
        rw [length,budget_block (by omega)]
        rfl
      obtain ⟨first,tail,firstLen,tailLen,merge⟩ := split_exact peers split
      obtain ⟨plan,planEq⟩ := block_schedule s first firstLen
      have live := admission.block s regions stack state inside preserved pc loaded executable permission eager empty
      obtain ⟨middle,mid,trace,path,midView,midSystem,midRAM,midEffects,midPerm,midEager,headSegment,headFixed⟩ :=
        run_block live platform ready permission metadata view plan
      have effect : RoundEffect linked s mid := by
        cases path with
        | intro _ _ _ _ _ result frame _ _ _ _ _ _ _ _ _ copied =>
          exact block_effect live.sha regions result frame copied
      have midStack := block_stack_region effect
      have midCounter := block_counter_region effect
      have origStack : wholeFrame mid = wholeFrame start := by unfold wholeFrame; rw [effect.stack,stack]
      have origCounter : counterRegion mid = counterRegion start := by unfold counterRegion; rw [effect.state,state]
      have sub := (next_output effect regions.output).2
      have kept (a : Addr) (hs : ¬ (wholeFrame start).Contains a)
          (hc : ¬ (counterRegion start).Contains a) (ho : ¬ (outputRegion start).Contains a) :
          mid.mem.read8 a = s.mem.read8 a :=
        effect.frame a (fun h => hs (origStack ▸ midStack.symm ▸ h))
          (fun h => hc (origCounter ▸ midCounter.symm ▸ h)) (fun i hi eq => ho (inside a
            (eq.symm ▸ caller_region_contains_offset (outputRegion s) regions.output i
              (Nat.lt_of_lt_of_le hi (Nat.min_le_left ..)))))
      have midLoaded : WrapperLoaded linked (wrappedAddress linked) mid.mem := by
        intro j hj
        let a := wrappedAddress linked + BitVec.ofNat 64 j
        have hit : (wrapperRegion linked).Contains a :=
          caller_region_contains_offset (wrapperRegion linked) (wrapped_fits linked) j
            (by change j < 156; rw [image_length] at hj; omega)
        refine (kept a (fun h => admission.wrapper a ⟨hit,h⟩) (fun h =>
          admission.wrapperState a ⟨hit,counter_inside_state ?_ a h⟩)
          (fun h => admission.wrapperOutput a ⟨hit,h⟩)).trans (loaded j hj)
        unfold stateRegion at *
        rw [← state]
        exact regions.state
      have smaller : remaining mid < n := by
        rw [effect.remainder,← count]
        exact Reference.chunk_decreases _ positive
      have tailBudget : tail.length = loopBudget (remaining mid) := by rw [effect.remainder]; exact tailLen
      obtain ⟨final,out,observed,rest,done,lastView,lastSystem,lastRAM,lastEffects,lastPerm,lastEager,lastSegment,lastFixed⟩ :=
        ih _ smaller mid middle (regions.advance effect) (effect.stack.trans stack)
          (effect.state.trans state) (fun a h => inside a (sub a h))
          (fun a hs hc ho => (kept a hs hc ho).trans (preserved a hs hc ho))
          effect.pc midLoaded ((sameExec midPerm _ _).trans executable) (ready.trans midSystem)
          (fun a => (permission a).trans (midPerm a)) (eager.trans midEager) (metadata.trans midRAM) midView tail tailBudget rfl
      refine ⟨final,out,trace.events linked ++ observed,?_,LoopEffect.prepend regions positive effect done,lastView,
        midSystem.trans lastSystem,midRAM.trans lastRAM,midEffects.trans lastEffects,
        fun a => (midPerm a).trans (lastPerm a),midEager.trans lastEager,?_,headFixed.trans lastFixed⟩
      have full := LoopRun.more positive path effect rest
      rw [planEq,merge] at full
      · exact full
      · have segment := headSegment.append lastSegment
        rw [planEq,merge] at segment
        exact segment

end Discv5.Random.RISCV64
