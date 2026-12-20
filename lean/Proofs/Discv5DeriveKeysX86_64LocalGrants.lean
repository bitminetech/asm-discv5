import Proofs.Discv5DeriveKeysX86_64Patterns

namespace Discv5.DeriveKeys.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.Poly1305.X86_64 (move_effect localAccesses DataGrants DataPermitted execute_live_before)
open Crypto.P256.PointLoad.X86_64 (parentTrace local_observations scalar_access)
open Crypto.Kzg.FrFromBytes.X86_64 (wrapper_form)

set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

variable {s t u v : Cpu} {layout : LinkLayout} {a : Authority}

open Crypto.Poly1305.X86_64 (data_grants_append push_grants caller_enter_execution
  entered_caller_state callerEnter callerStack enteredCaller)
open Crypto.HMACSHA256.X86_64 (saveSlots savedBase release_step releaseFrame returnSlots popInstruction)
open Crypto.ChaCha20.X86_64 (returnInstr)
open Crypto.Kzg.FrMul.X86_64 (restore_grants)

theorem Grants.entryData (g : Grants layout s a) (live : s.ms = none) : DataGrants a entry s := by
  rw [entry, data_grants_append, caller_enter_execution _ _ _ live]
  constructor
  · rw [callerEnter, data_grants_append]
    refine ⟨push_grants a s saveSlots live ?_, ⟨[], rfl, by simp⟩, trivial⟩
    intro i bound j limit _
    change i < 8 * 6 at bound
    apply g.stackWrite.write
    have hit := caller_region_contains_offset _ g.stackWrite.extent (2080 - (i + 8) + j)
      (by change 2080 - (i + 8) + j < 2088; omega)
    have eq : (stack s).base + BitVec.ofNat 64 (2080 - (i + 8) + j) =
        s.regs.get .rsp - BitVec.ofNat 64 (i + 8) + BitVec.ofNat 64 j := by
      simp only [stack, frameSP, BitVec.ofNat_add]
      bv_omega
    rw [eq] at hit
    exact hit
  · have entered := entered_caller_state s 760 7
    have sp : (enteredCaller s 760 7).regs.get .rsp = frameSP s := by
      rw [entered.2.2.1, Regs.get_set_same, callerStack, BitVec.sub_sub]; rfl
    apply access_grant
    rw [args_accesses _ (entered.1.trans live), sp]
    simp only [List.forall_mem_cons, List.not_mem_nil]
    exact ⟨idle_allowed _, idle_allowed _, idle_allowed _, idle_allowed _, idle_allowed _,
      g.stackWord _ _ (by decide), g.stackWord _ _ (by decide), g.stackWord _ _ (by decide),
      idle_allowed _, idle_allowed _, idle_allowed _, by simp⟩

theorem Grants.setupData (g : Grants layout s a) (b : Setup) (active : Active s t) :
    DataGrants a b.code t := by
  apply access_grant
  cases b <;> simp only [Setup.code, salt_accesses _ active.live, extract_accesses _ active.live,
    label_accesses _ active.live, ids_accesses _ active.live, expand_accesses _ active.live,
    active.stack, List.forall_mem_cons]
  all_goals repeat' first | exact idle_allowed _ | exact g.stackWord _ _ (by decide) | constructor
  all_goals simp

theorem Grants.publishData (g : Grants layout s a) (active : Active s t) :
    DataGrants a publishCode t := by
  apply access_grant
  rw [publish_accesses _ active.live, active.stack, active.destination]
  simp only [List.forall_mem_cons]
  repeat' first | exact idle_allowed _ | exact g.stackWord _ _ (by decide) |
    exact g.outputWord _ (by decide) | constructor
  all_goals simp

private theorem restore_data {a : Authority} (slots : List (GPR × Nat)) (s : Cpu)
    (grants : Crypto.Kzg.FrMul.X86_64.DataGrants a (slots.map popInstruction ++ [returnInstr]) s) :
    DataGrants a (slots.map popInstruction ++ [returnInstr]) s := by
  induction slots generalizing s with
  | nil => exact grants
  | cons item rest ih => exact ⟨grants.1, ih _ grants.2⟩

theorem Grants.leaveData (g : Grants layout s a) (ready : ReadyToLeave s t) :
    DataGrants a leave t := by
  change DataGrants a
    (⟨.bin .add .q (.reg .rsp) (.imm 760#64), 7⟩ :: (returnSlots.map popInstruction ++ [returnInstr])) t
  refine ⟨⟨[], rfl, by simp⟩, ?_⟩
  rw [release_step _ _ _ ready.live]
  apply restore_data
  refine restore_grants returnSlots (savedBase s) 0 (releaseFrame t 760 7)
    ready.live ?_ (by decide +kernel) (by decide) ?_
  · change (t.regs.set .rsp (t.regs.get .rsp + 760#64)).get .rsp = _
    rw [Regs.get_set_same, ready.stack, savedBase, frameSP]
    bv_omega
  · intro j _ _ fit
    change j + 8 ≤ 56 at fit
    obtain ⟨_, eq, permit⟩ := g.stackWord false (760+j) (by omega)
    cases eq
    have same : savedBase s + BitVec.ofNat 64 j = frameSP s + BitVec.ofNat 64 (760+j) := by
      rw [savedBase, frameSP, BitVec.ofNat_add]; bv_omega
    rw [same]
    exact permit _ List.mem_cons_self

theorem Grants.callData (g : Grants layout s a) (sp : t.regs.get .rsp = frameSP s) :
    DataPermitted a ⟨true, t.regs.get .rsp - 8#64, 8⟩ := by
  rintro p ⟨i, bound, rfl⟩
  change i < 8 at bound
  apply g.stackWrite.write
  have hit := caller_region_contains_offset _ g.stackWrite.extent (1264 + i)
    (by change 1264 + i < 2088; omega)
  rw [BitVec.ofNat_add, ← BitVec.add_assoc,
    show (stack s).base + BitVec.ofNat 64 1264 = t.regs.get .rsp - 8#64 by
      simp only [stack, sp]; bv_omega] at hit
  exact hit

end Discv5.DeriveKeys.X86_64
