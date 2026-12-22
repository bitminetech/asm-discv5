import ImportedProofs.Secp256k1Sign.InitBadExitARM64

namespace Discv5.Init.ARM64.Example

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Crypto.Secp256k1.PublicKey.ARM64 (Image imagesAt)
open RecordBuild.Change (window)

set_option maxRecDepth 56000
set_option maxHeartbeats 4200000

theorem impossible {d} (ok : config.scalar = some d) : False := by
  rw [invalid] at ok
  contradiction

theorem front_access : FrontAccess plan 0 cpu config := by
  refine ⟨launch,isolation,start_access,fun _ _ _ h _ => exit_access h,?_,?_⟩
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
  refine ⟨stage_access,outside_output (b := 919664) (n := 96) (by decide) (by decide),?_⟩
  intro _ _ _ _ h
  exact False.elim (impossible h.run.front.scalar)

theorem text : TextLoans tablePlan 0 cpu config := by
  refine ⟨open_text,?_,?_,?_⟩
  · intro _ _ _ _ h
    exact False.elim (impossible h.run.front.scalar)
  · intro _ _ _ _ h
    exact False.elim (impossible h.run.front.scalar)
  · have total : size plan = 360 := extent_eq
    rw [total]
    exact outside_output (b := 2097152) (by decide) (by decide)

def regionAt (base : Address) (n : Nat) (q : Address) :=
  ∃ i < n, q = base + BitVec.ofNat 64 i

def scope : Crypto.Baseline.BorrowScope where
  shared q := regionAt args.base extent q ∨ regionAt args.config 152 q
  exclusive := regionAt args.sp 2256

theorem rights : FrameRights scope args :=
  ⟨fun i hi => .inl (.inl ⟨i,hi,rfl⟩),fun i hi => ⟨i,hi,rfl⟩,
    fun i hi => .inl (.inr ⟨i,hi,rfl⟩)⟩

def parameters : Parameters := ⟨args,plan,tablePlan,0⟩

def invocation : Invocation parameters :=
  ⟨config,cpu,resources,text,scope,rights,image⟩

theorem inhabited : Nonempty (Invocation parameters) := ⟨invocation⟩

theorem witness : ∃ z, Ran invocation z ∧ Agrees invocation z ∧ Returns invocation z ∧
    Safe invocation z ∧ Bounded invocation z ∧ z.out.readReg64 .x0 = 2 := by
  obtain ⟨z,h,agree⟩ := invocation.run
  refine ⟨z,h,agree,h.returns,h.safe,h.bounded,?_⟩
  have bad : invocation.config.scalar = none := invalid
  have status := agree.status
  have ref : reference invocation.config = (2,none) := by rw [reference,bad]
  rw [ref] at status
  exact status

end Discv5.Init.ARM64.Example
