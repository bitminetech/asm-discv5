import ImportedProofs.Secp256k1Sign.InitBadMemoryX86_64
import Equal.Discv5InitX86_64

namespace Discv5.Init.X86_64.Example

open X86
open Crypto.X86_64 (byteView)
open Discv5.Baseline (Address)
open Crypto.Secp256k1.PublicKey.X86_64 (Image family)
open Crypto.Keccak256 (byteLength)
open RecordBuild.Change (window)

set_option maxRecDepth 64000
set_option maxHeartbeats 5000000

theorem off_link {b n : Nat} (fit : b+n ≤ 2^64)
    (away : b+n ≤ 917496 ∨ 917504 ≤ b) :
    OffLink args (BitVec.ofNat 64 b) n := by
  intro i hi
  change 8 ≤ (BitVec.ofNat 64 b + BitVec.ofNat 64 i - 917496#64).toNat
  rw [BitVec.toNat_sub,location (by omega)]
  change 8 ≤ (2^64 - 917496 + (b + i)) % 2^64
  omega

def plan : LeafPlan args :=
  ⟨.linuxNode,⟨by decide,by decide⟩,by decide,
    off_link (b := 131072) (by decide) (by decide),
    off_link (b := 393216) (by decide) (by decide),by decide,by decide⟩

theorem outside_stage {b n : Nat} (fit : b+n ≤ 2^64)
    (away : b+n ≤ 917496 ∨ 919664 ≤ b) :
    OutsideStage plan (BitVec.ofNat 64 b) n := by
  refine ⟨off_link fit (by omega),?_⟩
  intro i hi j hj eq
  have same := congrArg BitVec.toNat eq
  change (BitVec.ofNat 64 b + BitVec.ofNat 64 i).toNat =
    (917568#64 + BitVec.ofNat 64 j).toNat at same
  rw [location (by omega),location (by omega)] at same
  omega

theorem outside_save {q : Address} (sep : q.toNat < 919672 ∨ 919720 ≤ q.toNat) :
    Outside cpu q := by
  change 48 ≤ (q - 919672#64).toNat
  rw [BitVec.toNat_sub]
  change 48 ≤ (2^64 - 919672 + q.toNat) % 2^64
  omega

theorem isolation : Isolation plan cpu := by
  refine ⟨⟨outside_stage (b := 131072) (by decide) (by decide),fun _ h => h.config⟩,
    ⟨outside_stage (b := 393216) (by decide) (by decide),fun _ h => h.output⟩,?_,
    ⟨outside_stage (b := 919672) (by decide) (by decide),fun _ h => h.saved⟩⟩
  intro i hi
  apply outside_save
  left
  change i < 245392 at hi
  change (393216#64 + BitVec.ofNat 64 i).toNat < 919672
  rw [location (by omega)]
  omega

def tablePlan : TablePlan plan :=
  ⟨isolation.config.stage,outside_stage (b := 2093200) (n := labels.length)
    (by decide +kernel) (by decide +kernel)⟩

theorem outside_output {b n : Nat} (fit : b+n ≤ 2^64) (away : 919664 ≤ b) :
    OutsideOutput plan (BitVec.ofNat 64 b) n := by
  refine ⟨off_link fit (by omega),?_,?_⟩
  · intro i hi j hj eq
    have same := congrArg BitVec.toNat eq
    change (BitVec.ofNat 64 b + BitVec.ofNat 64 i).toNat =
      (BitVec.ofNat 64 393216 + BitVec.ofNat 64 j).toNat at same
    rw [location (by omega),location (by omega)] at same
    omega
  · intro i hi j hj eq
    have same := congrArg BitVec.toNat eq
    change (BitVec.ofNat 64 b + BitVec.ofNat 64 i).toNat =
      (BitVec.ofNat 64 395312 + BitVec.ofNat 64 j).toNat at same
    rw [location (by omega),location (by omega)] at same
    omega


end Discv5.Init.X86_64.Example
