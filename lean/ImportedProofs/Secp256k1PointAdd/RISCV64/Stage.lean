import ImportedProofs.Secp256k1PointAdd.RISCV64.StageValues

namespace Discv5.Imported.Secp256k1PointAdd.RISCV64

open Secp256k1PointDouble (Point FieldElement prime montgomeryPoint montgomeryDecode
  prime_positive prime_le_radix residue_reduced b3_reduced b3_decodes montgomery_residue Valid)

open Crypto.RISCV64 (Addr CPU)
open Crypto.RISCV64.Linked (Replay fragment_replay)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.X25519.Invert.RISCV64 (Op DataGrants execute observations)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (allPerm_true_iff)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.P256.ModMul.RISCV64 (resultRegion stackRegion)
open ARM64 (SlotMap readMap applyMap)

private theorem frame_address_plain (r) (i) (s : CPU) : ((frameAddress r i).accesses s).drop 1 = [] := by
  unfold frameAddress
  split <;> rfl

private theorem operand_address_plain (r) (operand) (s : CPU) :
    ((operandAddress r operand).accesses s).drop 1 = [] := by
  cases operand
  · apply frame_address_plain
  · rfl

private theorem arguments_grants (stage : Stage) (off : Nat) (s : CPU) :
    DataGrants (arguments stage ++ [branch stage off]) s := by
  apply Secp256k1PointAffine.RISCV64.plain_grants
  intro op member t
  simp only [arguments, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · apply frame_address_plain
  · apply operand_address_plain
  · apply operand_address_plain
  · rfl
  · rfl

def stageTrace (stage : Stage) (off : Nat) (s : CPU) :=
  observations (arguments stage ++ [branch stage off]) s ++
  observations (childCode stage.operation) (callee stage off s)

def stageRun (stage : Stage) (off : Nat) (s : CPU) :=
  execute (childCode stage.operation) (callee stage off s)

theorem stage_step {base : Addr} {inv : Invocation base} {s : CPU} {map next : SlotMap}
    {stage : Stage} {off : Nat} (hit : (stage, off) ∈ stageSites)
    (state : BodyState inv s (base + BitVec.ofNat 64 (off - 8)))
    (view : LocalView inv.cpu s.mem map) (updated : applyMap map stage = some next) :
    let out := stageRun stage off s
    Replay (familyAt base) s (stageTrace stage off s) out ∧
    BodyState inv out (base + BitVec.ofNat 64 (off + 4)) ∧ LocalView inv.cpu out.mem next ∧
    (∀ p, ¬ (childDataStack inv.cpu).Contains p → ¬ (slotRegion inv.cpu stage.result).Contains p →
      out.mem.cells p = s.mem.cells p) := by
  classical
  cases la : readMap map stage.left with
  | none => simp [applyMap, la] at updated
  | some a =>
    cases rb : readMap map stage.right with
    | none => simp [applyMap, la, rb] at updated
    | some b =>
      simp only [applyMap, la, rb] at updated
      change some (fun i => if i = stage.result then some (stage.operation.eval a b) else map i) = some next at updated
      have mapEq := Option.some.inj updated
      subst next
      let t := callee stage off s
      let out := stageRun stage off s
      have c := called hit state.pc
      have d := (site_checked (base := base) hit).1
      have setup : Replay (familyAt base) s (observations (arguments stage ++ [branch stage off]) s) t := by
        change Replay _ _ _ (execute (arguments stage ++ [branch stage off]) s)
        exact fragment_replay d state.pc state.loaded (code_grants state.permits .wrapper) (arguments_grants stage off s)
      have left := operand_value state view stage.left la
      have right := operand_value state view stage.right rb
      have table := table_value state
      have field : FieldAccess t := by
        refine ⟨child_footprints state.pointers c, ?_, ?_, ?_, ?_⟩
        · rw [c.memory, c.modulus, state.pointers.modulus]; exact table.1
        · rw [c.memory, c.modulus, state.pointers.modulus]; exact table.2
        · rw [c.memory, c.left]; exact left.1
        · rw [c.memory, c.right]; exact right.1
      have stateAt : BodyState inv s s.pc := ⟨rfl, state.pointers, state.loaded, state.permits, state.grants, state.frame⟩
      have child := child_replay stage.operation (setup.keeps_code state.loaded) c.pc
        (setup.keeps_exec (code_grants state.permits (.child stage.operation))) (child_grants stateAt c)
      have run := setup.append child
      have effect := child_effect stage.operation t field
      have opSite : ∃ i, off = 2 * i := by
        have checked : (stageSites.map Prod.snd).all (fun i => i % 2 == 0) = true := by decide +kernel
        have member : off ∈ stageSites.map Prod.snd := List.mem_map.mpr ⟨(stage, off), hit, rfl⟩
        have even := beq_iff_eq.mp (List.all_eq_true.mp checked _ member)
        exact ⟨off / 2, by omega⟩
      have ended : out.pc = base + BitVec.ofNat 64 (off + 4) := by
        rw [show out.pc = _ from effect.returns, c.link]
        rcases opSite with ⟨i, rfl⟩
        have even : ((base + BitVec.ofNat 64 (2 * i + 4)).toNat) % 2 = 0 := by
          have align : base.toNat % 2 = 0 := inv.codeAligned .wrapper
          rw [BitVec.toNat_add, BitVec.toNat_ofNat]
          omega
        exact Crypto.HMACSHA256.RISCV64.aligned_link _ even
      have scratch := child_stack_base (state.pointers.called c)
      have result := result_region state.pointers c
      have changed (p : Addr) (a : ¬ (childDataStack inv.cpu).Contains p)
          (b : ¬ (slotRegion inv.cpu stage.result).Contains p) : out.mem.cells p = s.mem.cells p := by
        exact (effect.frame p (scratch.symm ▸ a) (result.symm ▸ b)).trans (congrArg (·.cells p) c.memory)
      have stackExtent := inv.stackRead.extent
      refine ⟨run, ⟨ended, (state.pointers.called c).after effect, run.keeps_code state.loaded,
        fun p => (run.keeps_permissions p).trans (state.permits p),
        fun a grant => run.keeps_access a (state.grants a grant), ?_⟩, ?_, changed⟩
      · intro p outside
        have scratchOutside : ¬ (childDataStack inv.cpu).Contains p :=
          fun m => outside (regionSlice_inside _ _ _ stackExtent (by decide : 0 + 32 ≤ 592) _ m)
        have outputOutside : ¬ (slotRegion inv.cpu stage.result).Contains p :=
          fun m => outside (slot_inside stackExtent _ _ m)
        exact (changed p scratchOutside outputOutside).trans (state.frame p outside)
      · intro i v hv
        by_cases same : i = stage.result
        · subst i
          have outPtr : t.reg 10 = (slotRegion inv.cpu stage.result).base :=
            c.output.trans (by rw [slot_base, state.pointers.stack])
          simp only [if_true] at hv
          have val := effect.value
          rw [c.memory, c.left, c.right, outPtr] at val
          change slotValue inv.cpu out.mem stage.result = _ at val
          rw [val]
          exact ⟨residue_reduced ..,
            (montgomery_residue _ _ _ right.1).trans (by rw [left.2, right.2, Option.some.inj hv])⟩
        · simp only [if_neg same] at hv
          rw [slot_values_agree stackExtent i (fun p hit =>
            changed p (fun bad => scratch_apart stackExtent i p ⟨bad, hit⟩)
              (fun bad => slots_separate stackExtent same p ⟨hit, bad⟩))]
          exact view i v hv

end Discv5.Imported.Secp256k1PointAdd.RISCV64
