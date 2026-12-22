import ImportedProofs.Secp256k1Sign.InitBadStartRISCV64

namespace Discv5.Init.RISCV64.Example

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RISCV64.UserRAM
open Discv5.Reseed.RISCV64 (VirtualState PeerPlatform)
open Crypto.Secp256k1.PublicKey.RISCV64 (Image imagesAt codeRegion)
open RecordBuild.Change (window)

set_option maxRecDepth 58000
set_option maxHeartbeats 5200000

theorem impossible {d} (ok : config.scalar = some d) : False := by
  rw [invalid] at ok
  contradiction

theorem front_access : FrontAccess plan ordinary cpu config := by
  refine ⟨launch,isolation,start_access,by decide +kernel,?_,?_⟩
  · intro _ _ _ _ _ yes
    exact False.elim (impossible yes)
  · intro _ _ _ _ _ _ _ _ run
    exact False.elim (impossible run.scalar)

theorem stage_access : StageAccess tablePlan ordinary cpu config := by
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

theorem resources : Resources tablePlan ordinary cpu config := by
  exact ⟨stage_access,outside_output (b := 917504) (n := 104) (by decide) (by decide)⟩

theorem text_loans : TextLoans tablePlan ordinary cpu config := by
  refine ⟨open_text,?_,?_,?_⟩
  · intro _ _ _ _ h
    exact False.elim (impossible h.run.front.scalar)
  · intro _ _ _ _ h
    exact False.elim (impossible h.run.front.scalar)
  · have total : size plan = 348 := extent_eq
    rw [total]
    exact outside_output (b := 2097152) (by decide) (by decide)

def boot : Boot tablePlan ordinary config :=
  ⟨cpu,entered,initial,installed,aligned,resources,text_loans⟩

end Discv5.Init.RISCV64.Example
