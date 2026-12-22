import ImportedProofs.Secp256k1Sign.InitDecodeMain0RISCV64
import ImportedProofs.Secp256k1Sign.InitDecodeMain1RISCV64
import ImportedProofs.Secp256k1Sign.InitDecodeMain2RISCV64
import ImportedProofs.Secp256k1Sign.InitDecodeMain3RISCV64
import ImportedProofs.Secp256k1Sign.InitDecodeMain4RISCV64
import ImportedProofs.Secp256k1Sign.InitDecodeMain5RISCV64
import ImportedProofs.Secp256k1Sign.InitDecodeLift0RISCV64
import ImportedProofs.Secp256k1Sign.InitDecodeLift1RISCV64
import ImportedProofs.Secp256k1Sign.InitDecodeLift2RISCV64
import ImportedProofs.Secp256k1Sign.InitDecodeLift3RISCV64
import ImportedProofs.Secp256k1Sign.InitDecodeLift4RISCV64
import ImportedProofs.Secp256k1Sign.InitDecodeLift5RISCV64
import ImportedProofs.Secp256k1Sign.InitDecodeLift6RISCV64
import ImportedProofs.Secp256k1Sign.InitDecodeLift7RISCV64
import ImportedProofs.Secp256k1Sign.InitDecodePower0RISCV64
import ImportedProofs.Secp256k1Sign.InitDecodePower1RISCV64
import ImportedProofs.Secp256k1Sign.InitDecodePower2RISCV64
import ImportedProofs.Secp256k1Sign.InitDecodeMultiply0RISCV64
import ImportedProofs.Secp256k1Sign.InitDecodeMultiply1RISCV64
import ImportedProofs.Secp256k1Sign.InitDecodeMultiply2RISCV64
import ImportedProofs.Secp256k1Sign.InitDecodeMultiply3RISCV64
import ImportedProofs.Secp256k1Sign.InitDecodeMultiply4RISCV64
import ImportedProofs.Secp256k1Sign.InitDecodeMultiply5RISCV64
import ImportedProofs.Secp256k1Sign.InitDecodeMultiply6RISCV64
import ImportedProofs.Secp256k1Sign.InitDecodeMultiply7RISCV64
import ImportedProofs.Secp256k1Sign.InitDecodeMultiply8RISCV64
import ImportedProofs.Secp256k1Sign.InitDecodeMultiply9RISCV64
import ImportedProofs.Secp256k1Sign.InitDecodeMultiply10RISCV64
import ImportedProofs.Secp256k1Sign.InitDecodeMultiply11RISCV64
import ImportedProofs.Secp256k1Sign.InitDecodeMultiply12RISCV64
import ImportedProofs.Secp256k1Sign.InitDecodeAdd0RISCV64
import ImportedProofs.Secp256k1Sign.InitDecodeAdd1RISCV64
import ImportedProofs.Secp256k1Sign.InitDecodeAdd2RISCV64
import ImportedProofs.Secp256k1Sign.InitDecodeSubtract0RISCV64
import ImportedProofs.Secp256k1Sign.InitDecodeSubtract1RISCV64
import ImportedProofs.Secp256k1Sign.InitDecodeAffine0RISCV64
import ImportedProofs.Secp256k1Sign.InitDecodeAffine1RISCV64
import ImportedProofs.Secp256k1PointAffine.RISCV64.UserProjected
import Proofs.Secp256k1Decompress.RISCVOutcome
import ImportedProofs.Discv5ReseedRISCV64.UserSHAPath
import Models.RISCV64RAMFrame

namespace Discv5.Init.RISCV64.Expand

open Crypto.Secp256k1.Decompress.RISCV64
open Crypto.Secp256k1
open Discv5.Imported.Secp256k1PointAffine.RISCV64 (affine_projected_user)


open LeanRV64D
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Images Loaded)
open Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (address_reconstruct)
open Crypto.X25519.Invert.RISCV64 (Op callerInstruction valid)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)

structure UserCertificates {ι : Type} (images : Images ι) : Prop where
  packed : ∀ r chunk, chunk ∈ images.bytes r → ChunkPacked chunk
  valid : ∀ r chunk op, chunk ∈ images.bytes r → images.decoder r chunk = some op → valid op = true
  decoder : ∀ r m, UserDecodeProfile m → ∀ i < (images.bytes r).length,
    ChunkImageDecodeAt callerInstruction (images.decoder r) (images.bytes r) m i


set_option maxHeartbeats 40000000
set_option maxRecDepth 100000

private theorem decode0 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (hi : i < ((imagesAt 0).bytes .main).length) :
    ChunkImageDecodeAt callerInstruction ((imagesAt 0).decoder .main)
      ((imagesAt 0).bytes .main) m i := by
  have length : ((imagesAt 0).bytes .main).length = 175 := by decide +kernel
  rw [length] at hi
  by_cases i < 32
  · exact userMain0 m profile i (by omega) (by assumption)
  by_cases i < 64
  · exact userMain1 m profile i (by omega) (by assumption)
  by_cases i < 96
  · exact userMain2 m profile i (by omega) (by assumption)
  by_cases i < 128
  · exact userMain3 m profile i (by omega) (by assumption)
  by_cases i < 160
  · exact userMain4 m profile i (by omega) (by assumption)
  exact userMain5 m profile i (by omega) hi

private theorem decode1 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (hi : i < ((imagesAt 0).bytes (.lift .wrapper)).length) :
    ChunkImageDecodeAt callerInstruction ((imagesAt 0).decoder (.lift .wrapper))
      ((imagesAt 0).bytes (.lift .wrapper)) m i := by
  have length : ((imagesAt 0).bytes (.lift .wrapper)).length = 238 := by decide +kernel
  rw [length] at hi
  by_cases i < 32
  · exact userLift0 m profile i (by omega) (by assumption)
  by_cases i < 64
  · exact userLift1 m profile i (by omega) (by assumption)
  by_cases i < 96
  · exact userLift2 m profile i (by omega) (by assumption)
  by_cases i < 128
  · exact userLift3 m profile i (by omega) (by assumption)
  by_cases i < 160
  · exact userLift4 m profile i (by omega) (by assumption)
  by_cases i < 192
  · exact userLift5 m profile i (by omega) (by assumption)
  by_cases i < 224
  · exact userLift6 m profile i (by omega) (by assumption)
  exact userLift7 m profile i (by omega) hi

private theorem decode2 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (hi : i < ((imagesAt 0).bytes (.lift .power)).length) :
    ChunkImageDecodeAt callerInstruction ((imagesAt 0).decoder (.lift .power))
      ((imagesAt 0).bytes (.lift .power)) m i := by
  have length : ((imagesAt 0).bytes (.lift .power)).length = 85 := by decide +kernel
  rw [length] at hi
  by_cases i < 32
  · exact userPower0 m profile i (by omega) (by assumption)
  by_cases i < 64
  · exact userPower1 m profile i (by omega) (by assumption)
  exact userPower2 m profile i (by omega) hi

private theorem decode3 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (hi : i < ((imagesAt 0).bytes (.lift (.field .mul))).length) :
    ChunkImageDecodeAt callerInstruction ((imagesAt 0).decoder (.lift (.field .mul)))
      ((imagesAt 0).bytes (.lift (.field .mul))) m i := by
  have length : ((imagesAt 0).bytes (.lift (.field .mul))).length = 401 := by decide +kernel
  rw [length] at hi
  by_cases i < 32
  · exact userMultiply0 m profile i (by omega) (by assumption)
  by_cases i < 64
  · exact userMultiply1 m profile i (by omega) (by assumption)
  by_cases i < 96
  · exact userMultiply2 m profile i (by omega) (by assumption)
  by_cases i < 128
  · exact userMultiply3 m profile i (by omega) (by assumption)
  by_cases i < 160
  · exact userMultiply4 m profile i (by omega) (by assumption)
  by_cases i < 192
  · exact userMultiply5 m profile i (by omega) (by assumption)
  by_cases i < 224
  · exact userMultiply6 m profile i (by omega) (by assumption)
  by_cases i < 256
  · exact userMultiply7 m profile i (by omega) (by assumption)
  by_cases i < 288
  · exact userMultiply8 m profile i (by omega) (by assumption)
  by_cases i < 320
  · exact userMultiply9 m profile i (by omega) (by assumption)
  by_cases i < 352
  · exact userMultiply10 m profile i (by omega) (by assumption)
  by_cases i < 384
  · exact userMultiply11 m profile i (by omega) (by assumption)
  exact userMultiply12 m profile i (by omega) hi

private theorem decode4 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (hi : i < ((imagesAt 0).bytes (.lift (.field .add))).length) :
    ChunkImageDecodeAt callerInstruction ((imagesAt 0).decoder (.lift (.field .add)))
      ((imagesAt 0).bytes (.lift (.field .add))) m i := by
  have length : ((imagesAt 0).bytes (.lift (.field .add))).length = 66 := by decide +kernel
  rw [length] at hi
  by_cases i < 32
  · exact userAdd0 m profile i (by omega) (by assumption)
  by_cases i < 64
  · exact userAdd1 m profile i (by omega) (by assumption)
  exact userAdd2 m profile i (by omega) hi

private theorem decode5 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (hi : i < ((imagesAt 0).bytes (.lift (.field .sub))).length) :
    ChunkImageDecodeAt callerInstruction ((imagesAt 0).decoder (.lift (.field .sub)))
      ((imagesAt 0).bytes (.lift (.field .sub))) m i := by
  have length : ((imagesAt 0).bytes (.lift (.field .sub))).length = 54 := by decide +kernel
  rw [length] at hi
  by_cases i < 32
  · exact userSubtract0 m profile i (by omega) (by assumption)
  exact userSubtract1 m profile i (by omega) hi

private theorem decode6 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (hi : i < ((imagesAt 0).bytes (.affine .wrapper)).length) :
    ChunkImageDecodeAt callerInstruction ((imagesAt 0).decoder (.affine .wrapper))
      ((imagesAt 0).bytes (.affine .wrapper)) m i := by
  have length : ((imagesAt 0).bytes (.affine .wrapper)).length = 47 := by decide +kernel
  rw [length] at hi
  by_cases i < 32
  · exact userAffine0 m profile i (by omega) (by assumption)
  exact userAffine1 m profile i (by omega) hi

private theorem packed (r : Image) :
    ((imagesAt 0).bytes r).all (fun chunk =>
      @decide (ChunkPacked chunk) (by unfold ChunkPacked; infer_instance)) = true := by
    cases r with
    | main => decide +kernel
    | lift sub =>
      cases sub with
      | wrapper | power => decide +kernel
      | field k => cases k <;> decide +kernel
    | affine sub =>
      cases sub with
      | wrapper => decide +kernel
      | leaf k => cases k <;> decide +kernel

private theorem valid_ops (r : Image) :
    ((imagesAt 0).bytes r).all (fun chunk => ((imagesAt 0).decoder r chunk).any valid) = true := by
    cases r with
    | main => decide +kernel
    | lift sub =>
      cases sub with
      | wrapper | power => decide +kernel
      | field k => cases k <;> decide +kernel
    | affine sub =>
      cases sub with
      | wrapper => decide +kernel
      | leaf k => cases k <;> decide +kernel

theorem user_certificates (base : Addr) : UserCertificates (imagesAt base) where
  packed r c h := by
    have all : ((imagesAt base).bytes r).all (fun chunk =>
      @decide (ChunkPacked chunk) (by unfold ChunkPacked; infer_instance)) = true := packed r
    unfold ChunkPacked
    exact of_decide_eq_true (List.all_eq_true.mp all c h)
  valid r c op h eq := by
    have all : ((imagesAt base).bytes r).all (fun chunk =>
      ((imagesAt base).decoder r chunk).any valid) = true := valid_ops r
    simpa only [eq, Option.any] using (List.all_eq_true.mp all c h)
  decoder r m profile i h := by
    cases r with
    | main => exact decode0 m profile i h
    | lift sub =>
      cases sub with
      | wrapper => exact decode1 m profile i h
      | power => exact decode2 m profile i h
      | field k =>
        cases k with
        | mul => exact decode3 m profile i h
        | add => exact decode4 m profile i h
        | sub => exact decode5 m profile i h
    | affine sub =>
      cases sub with
      | wrapper => exact decode6 m profile i h
      | leaf k =>
        cases k with
        | power => exact decode2 m profile i h
        | multiply => exact decode3 m profile i h

end Discv5.Init.RISCV64.Expand
