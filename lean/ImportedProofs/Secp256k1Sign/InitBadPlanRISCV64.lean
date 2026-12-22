import ImportedProofs.Secp256k1Sign.InitBadMemoryRISCV64

namespace Discv5.Init.RISCV64.Example

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RISCV64.UserRAM
open Discv5.Reseed.RISCV64 (VirtualState PeerPlatform)
open Crypto.Secp256k1.PublicKey.RISCV64 (Image imagesAt codeRegion)
open RecordBuild.Change (window)

set_option maxRecDepth 58000
set_option maxHeartbeats 5200000

theorem visible {b n : Nat} (fit : b+n ≤ 4194304) :
    Visible flat (BitVec.ofNat 64 b) n := by
  intro i hi
  change (BitVec.ofNat 64 b + BitVec.ofNat 64 i).toNat < 4194304
  rw [location (by omega)]
  omega

theorem distinct : SeparateKey id args.stage := by
  intro i hi lo j hj eq
  have same := congrArg BitVec.toNat eq
  change (917680#64 + BitVec.ofNat 64 i).toNat = (917680#64 + BitVec.ofNat 64 j).toNat at same
  rw [location (by omega),location (by omega)] at same
  omega

theorem apart : ApartTail id args.output := by
  intro i hi j hj eq
  have same := congrArg BitVec.toNat eq
  change (393216#64 + BitVec.ofNat 64 i).toNat = (395312#64 + BitVec.ofNat 64 j).toNat at same
  rw [location (by omega),location (by omega)] at same
  omega

def plan : LeafPlan args :=
  ⟨.linuxNode,⟨by decide,by decide⟩,by decide,flat,
    ⟨id,executable,writable,ordinary,ordinary⟩,⟨id,executable,writable,ordinary⟩,
    ordinary,rfl,rfl,visible (b := 131072) (by decide),visible (b := 917680) (by decide),
    visible (b := 393216) (by decide),distinct,apart⟩

theorem outside_stage {b n : Nat} (fit : b+n ≤ 4194304)
    (off : b+n ≤ 917680 ∨ 919776 ≤ b) :
    OutsideStage plan (BitVec.ofNat 64 b) n := by
  refine ⟨visible fit,?_⟩
  intro i hi j hj eq
  have same := congrArg BitVec.toNat eq
  change (BitVec.ofNat 64 b + BitVec.ofNat 64 i).toNat =
    (917680#64 + BitVec.ofNat 64 j).toNat at same
  rw [location (by omega),location (by omega)] at same
  omega

def bucket : Bucket.RISCV64.Placement := ⟨id,executable,ordinary,writable,ordinary⟩

def tablePlan : TablePlan plan :=
  ⟨outside_stage (b := 131072) (by decide) (by decide),
    outside_stage (b := 2093872) (n := labels.length) (by decide +kernel) (by decide +kernel),
    bucket,⟨rfl,plan.stage,visible (b := 2093872) (n := labels.length) (by decide +kernel),
      visible (b := 131072) (by decide)⟩⟩

theorem common : CommonRAM tablePlan ordinary := ⟨rfl,rfl,rfl⟩

end Discv5.Init.RISCV64.Example
