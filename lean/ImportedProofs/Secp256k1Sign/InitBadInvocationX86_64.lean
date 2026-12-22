import ImportedProofs.Secp256k1Sign.InitBadStartX86_64

namespace Discv5.Init.X86_64.Example

open X86
open Crypto.X86_64 (byteView)
open Discv5.Baseline (Address)
open Crypto.Secp256k1.PublicKey.X86_64 (Image family)
open Crypto.Keccak256 (byteLength)
open RecordBuild.Change (window)

set_option maxRecDepth 64000
set_option maxHeartbeats 5000000

theorem impossible {d} (ok : config.scalar = some d) : False := by
  rw [invalid] at ok
  contradiction

theorem front_access : FrontAccess plan 0 cpu config := by
  refine ⟨launch,isolation,start_access,by rw [return_pc]; decide,?_,?_⟩
  · intro _ _ _ _ _ yes
    exact False.elim (impossible yes)
  · intro _ _ _ _ _ _ _ _ run
    exact False.elim (impossible run.scalar)

theorem stage_access : StageAccess tablePlan 0 cpu config := by
  refine ⟨front_access,pool,off_table,?_,?_,?_,?_,?_,?_⟩
  · intro _ _ _ h
    exact False.elim (impossible h.scalar)
  · intro _ _ _ h
    exact False.elim (impossible h.scalar)
  · intro _ _ _ h
    exact False.elim (impossible h.scalar)
  all_goals
    intro _ _ _ _ _ _ _ h
    exact False.elim (impossible h.front.scalar)

theorem resources : Resources tablePlan 0 cpu config := by
  exact ⟨stage_access,outside_output (b := 919672) (n := 56) (by decide) (by decide)⟩

theorem text : TextLoans tablePlan 0 cpu config := by
  refine ⟨open_text,?_,?_,?_⟩
  · intro _ _ _ _ h
    exact False.elim (impossible h.run.front.scalar)
  · intro _ _ _ _ h
    exact False.elim (impossible h.run.front.scalar)
  · have total : size plan = 371 := extent_eq
    rw [total]
    exact outside_output (b := 2097152) (by decide) (by decide)

def grants : Copy.X86_64.Grants where
  executable q := 2097152 ≤ q.toNat ∧ q.toNat < 2097523
  readable q := q.toNat < 4194304
  writable q := 917496 ≤ q.toNat ∧ q.toNat < 919720

open Discv5.RecordChange.X86_64 (accessScope)

theorem shared {b n : Nat} (fit : b+n ≤ 4194304)
    (apart : b+n ≤ 917496 ∨ 919720 ≤ b) :
    RecordBuild.Change.covers (accessScope grants).protected (BitVec.ofNat 64 b) n := by
  intro i hi
  left
  change canonical _ = true ∧ _ < 4194304 ∧ ¬(917496 ≤ _ ∧ _ < 919720)
  refine ⟨canonical_low _ ?_,?_⟩ <;> rw [location (by omega)] <;> omega

theorem exclusive {b n : Nat} (low : 917496 ≤ b) (high : b+n ≤ 919720) :
    RecordBuild.Change.covers (accessScope grants).exclusive (BitVec.ofNat 64 b) n := by
  intro i hi
  change canonical _ = true ∧ _ < 4194304 ∧ 917496 ≤ _ ∧ _ < 919720
  refine ⟨canonical_low _ ?_,?_⟩ <;> rw [location (by omega)] <;> omega

theorem rights : FrameRights (accessScope grants) args :=
  ⟨shared (b := 2097152) (n := 371) (by decide) (by decide),
    exclusive (b := 917504) (n := 2216) (by decide) (by decide),
    exclusive (b := 917496) (n := 8) (by decide) (by decide),
    shared (b := 919720) (n := 8) (by decide) (by decide),
    shared (b := 131072) (n := 152) (by decide) (by decide)⟩

theorem image : Installed plan.link grants.executable args.base cpu := by
  refine ⟨by decide +kernel,initial,?_⟩
  intro i hi
  change i < 371 at hi
  change canonical (2097152#64 + BitVec.ofNat 64 i) = true ∧
    2097152 ≤ (2097152#64 + BitVec.ofNat 64 i).toNat ∧ (2097152#64 + BitVec.ofNat 64 i).toNat < 2097523
  refine ⟨canonical_low _ ?_,?_⟩ <;> rw [location (by omega)] <;> omega

def parameters : Parameters := ⟨args,plan,tablePlan,0⟩

def invocation : Invocation parameters :=
  ⟨config,cpu,resources,text,grants,rights,image⟩

theorem inhabited : Nonempty (Invocation parameters) := ⟨invocation⟩

theorem witness : ∃ z, Ran invocation z ∧ Agrees invocation z ∧ Returns invocation z ∧
    Safe invocation z ∧ Bounded invocation z ∧ z.out.regs.rax = 2 := by
  obtain ⟨z,h,agree⟩ := invocation.run
  refine ⟨z,h,agree,h.returns,h.safe,h.bounded,?_⟩
  have bad : invocation.config.scalar = none := invalid
  have status := agree.status
  have ref : reference invocation.config = (2,none) := by rw [reference,bad]
  rw [ref] at status
  exact status

end Discv5.Init.X86_64.Example
