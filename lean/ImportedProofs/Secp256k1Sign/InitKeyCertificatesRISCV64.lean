import ImportedProofs.Secp256k1Sign.InitKeyDecodeMain0RISCV64
import ImportedProofs.Secp256k1Sign.InitKeyDecodeMain1RISCV64
import ImportedProofs.Secp256k1Sign.InitKeyDecodeMain2RISCV64
import ImportedProofs.Secp256k1Sign.InitKeyDecodeMain3RISCV64
import ImportedProofs.Secp256k1Sign.InitKeyDecodeMain4RISCV64
import ImportedProofs.Secp256k1Sign.InitKeyDecodeMain5RISCV64
import ImportedProofs.Secp256k1Sign.InitKeyDecodeMain6RISCV64
import ImportedProofs.Secp256k1Sign.InitKeyDecodeMain7RISCV64
import ImportedProofs.Secp256k1Sign.InitKeyDecodeMain8RISCV64
import ImportedProofs.Secp256k1Sign.InitKeyDecodeMul0RISCV64
import ImportedProofs.Secp256k1Sign.InitKeyDecodeMul1RISCV64
import ImportedProofs.Secp256k1Sign.InitKeyDecodeMul2RISCV64
import ImportedProofs.Secp256k1Sign.InitKeyDecodeMul3RISCV64
import ImportedProofs.Secp256k1Sign.InitKeyDecodeAdd0RISCV64
import ImportedProofs.Secp256k1Sign.InitKeyDecodeAdd1RISCV64
import ImportedProofs.Secp256k1Sign.InitKeyDecodeAdd2RISCV64
import ImportedProofs.Secp256k1Sign.InitKeyDecodeAdd3RISCV64
import ImportedProofs.Secp256k1Sign.InitKeyDecodeAdd4RISCV64
import ImportedProofs.Secp256k1Sign.InitKeyDecodeAdd5RISCV64
import ImportedProofs.Secp256k1Sign.InitKeyDecodeAdd6RISCV64
import ImportedProofs.Secp256k1Sign.InitKeyDecodeAdd7RISCV64
import ImportedProofs.Secp256k1Sign.InitKeyDecodeAdd8RISCV64
import ImportedProofs.Secp256k1Sign.InitKeyDecodeDouble0RISCV64
import ImportedProofs.Secp256k1Sign.InitKeyDecodeDouble1RISCV64
import ImportedProofs.Secp256k1Sign.InitKeyDecodeDouble2RISCV64
import ImportedProofs.Secp256k1Sign.InitKeyDecodeDouble3RISCV64
import ImportedProofs.Secp256k1Sign.InitKeyDecodeDouble4RISCV64
import ImportedProofs.Secp256k1Sign.InitKeyDecodeDouble5RISCV64
import ImportedProofs.Secp256k1Sign.InitCertificatesRISCV64
import Proofs.Secp256k1PublicKey.RISCVEqual

namespace Discv5.Init.RISCV64.KeyCall

open Crypto.Secp256k1.PublicKey.RISCV64
open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.RISCV64 (Addr)
open Crypto.X25519.Invert.RISCV64 (callerInstruction valid)
open Discv5.Init.RISCV64.Expand (UserCertificates)

set_option maxHeartbeats 40000000
set_option maxRecDepth 100000

private theorem decode0 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (hi : i < ((imagesAt 0).bytes .main).length) :
    ChunkImageDecodeAt callerInstruction ((imagesAt 0).decoder .main)
      ((imagesAt 0).bytes .main) m i := by
  have length : ((imagesAt 0).bytes .main).length = 257 := by decide +kernel
  rw [length] at hi
  by_cases i < 32
  · exact keyMain0 m profile i (by omega) (by assumption)
  by_cases i < 64
  · exact keyMain1 m profile i (by omega) (by assumption)
  by_cases i < 96
  · exact keyMain2 m profile i (by omega) (by assumption)
  by_cases i < 128
  · exact keyMain3 m profile i (by omega) (by assumption)
  by_cases i < 160
  · exact keyMain4 m profile i (by omega) (by assumption)
  by_cases i < 192
  · exact keyMain5 m profile i (by omega) (by assumption)
  by_cases i < 224
  · exact keyMain6 m profile i (by omega) (by assumption)
  by_cases i < 256
  · exact keyMain7 m profile i (by omega) (by assumption)
  exact keyMain8 m profile i (by omega) hi

private theorem decode1 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (hi : i < ((imagesAt 0).bytes (.multiply .main)).length) :
    ChunkImageDecodeAt callerInstruction ((imagesAt 0).decoder (.multiply .main))
      ((imagesAt 0).bytes (.multiply .main)) m i := by
  have length : ((imagesAt 0).bytes (.multiply .main)).length = 125 := by decide +kernel
  rw [length] at hi
  by_cases i < 32
  · exact keyMul0 m profile i (by omega) (by assumption)
  by_cases i < 64
  · exact keyMul1 m profile i (by omega) (by assumption)
  by_cases i < 96
  · exact keyMul2 m profile i (by omega) (by assumption)
  exact keyMul3 m profile i (by omega) hi

private theorem decode2 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (hi : i < ((imagesAt 0).bytes (.multiply (.add .parent))).length) :
    ChunkImageDecodeAt callerInstruction ((imagesAt 0).decoder (.multiply (.add .parent)))
      ((imagesAt 0).bytes (.multiply (.add .parent))) m i := by
  have length : ((imagesAt 0).bytes (.multiply (.add .parent))).length = 271 := by decide +kernel
  rw [length] at hi
  by_cases i < 32
  · exact keyAdd0 m profile i (by omega) (by assumption)
  by_cases i < 64
  · exact keyAdd1 m profile i (by omega) (by assumption)
  by_cases i < 96
  · exact keyAdd2 m profile i (by omega) (by assumption)
  by_cases i < 128
  · exact keyAdd3 m profile i (by omega) (by assumption)
  by_cases i < 160
  · exact keyAdd4 m profile i (by omega) (by assumption)
  by_cases i < 192
  · exact keyAdd5 m profile i (by omega) (by assumption)
  by_cases i < 224
  · exact keyAdd6 m profile i (by omega) (by assumption)
  by_cases i < 256
  · exact keyAdd7 m profile i (by omega) (by assumption)
  exact keyAdd8 m profile i (by omega) hi

private theorem decode3 (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (hi : i < ((imagesAt 0).bytes (.multiply (.double .parent))).length) :
    ChunkImageDecodeAt callerInstruction ((imagesAt 0).decoder (.multiply (.double .parent)))
      ((imagesAt 0).bytes (.multiply (.double .parent))) m i := by
  have length : ((imagesAt 0).bytes (.multiply (.double .parent))).length = 172 := by decide +kernel
  rw [length] at hi
  by_cases i < 32
  · exact keyDouble0 m profile i (by omega) (by assumption)
  by_cases i < 64
  · exact keyDouble1 m profile i (by omega) (by assumption)
  by_cases i < 96
  · exact keyDouble2 m profile i (by omega) (by assumption)
  by_cases i < 128
  · exact keyDouble3 m profile i (by omega) (by assumption)
  by_cases i < 160
  · exact keyDouble4 m profile i (by omega) (by assumption)
  exact keyDouble5 m profile i (by omega) hi

private theorem packed (r : Image) :
    ((imagesAt 0).bytes r).all (fun chunk =>
      @decide (ChunkPacked chunk) (by unfold ChunkPacked; infer_instance)) = true := by
    cases r with
    | main => decide +kernel
    | multiply child =>
      cases child with
      | main => decide +kernel
      | add routine | double routine =>
        cases routine with
        | parent => decide +kernel
        | field k => cases k <;> decide +kernel
    | affine sub =>
      cases sub with
      | wrapper => decide +kernel
      | leaf k => cases k <;> decide +kernel

private theorem valid_ops (r : Image) :
    ((imagesAt 0).bytes r).all (fun chunk => ((imagesAt 0).decoder r chunk).any valid) = true := by
    cases r with
    | main => decide +kernel
    | multiply child =>
      cases child with
      | main => decide +kernel
      | add routine | double routine =>
        cases routine with
        | parent => decide +kernel
        | field k => cases k <;> decide +kernel
    | affine sub =>
      cases sub with
      | wrapper => decide +kernel
      | leaf k => cases k <;> decide +kernel

private abbrev productCode := (imagesAt 0).bytes (.multiply (.add (.field .mul)))
private abbrev productDecoder := (imagesAt 0).decoder (.multiply (.add (.field .mul)))
private abbrev liftDecoder := (Crypto.Secp256k1.Decompress.RISCV64.imagesAt 0).decoder (.lift (.field .mul))

private theorem decode_product (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (h : i < productCode.length) :
    ChunkImageDecodeAt callerInstruction productDecoder productCode m i := by
  have checked : productCode.all (fun chunk => decide (productDecoder chunk = liftDecoder chunk)) = true := by
    decide +kernel
  have member : productCode[i]! ∈ productCode := by
    rw [getElem!_pos productCode i h]
    exact List.getElem_mem h
  have same := of_decide_eq_true (List.all_eq_true.mp checked _ member)
  obtain ⟨w,ast,op,d,p,parsed⟩ := (Expand.user_certificates 0).decoder (.lift (.field .mul)) m profile i h
  exact ⟨w,ast,op,d,p,same.trans parsed⟩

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
    have reuse := (Expand.user_certificates 0).decoder
    cases r with
    | main => exact decode0 m profile i h
    | multiply child =>
      cases child with
      | main => exact decode1 m profile i h
      | add routine =>
        cases routine with
        | parent => exact decode2 m profile i h
        | field k =>
          cases k with
          | mul => exact decode_product m profile i h
          | add => exact reuse (.lift (.field .add)) m profile i h
          | sub => exact reuse (.lift (.field .sub)) m profile i h
      | double routine =>
        cases routine with
        | parent => exact decode3 m profile i h
        | field k =>
          cases k with
          | mul => exact decode_product m profile i h
          | add => exact reuse (.lift (.field .add)) m profile i h
          | sub => exact reuse (.lift (.field .sub)) m profile i h
    | affine child => exact reuse (.affine child) m profile i h

theorem family_address_even (base : Addr) (aligned : base.toNat % 2 = 0) (r : Image) :
    ((imagesAt base).address r).toNat % 2 = 0 := by
  have next (a : Addr) (n : Nat) (ha : a.toNat % 2 = 0) (hn : n % 2 = 0) :
      (a + BitVec.ofNat 64 n).toNat % 2 = 0 := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  have signed (a : Addr) (n : Int) (ha : a.toNat % 2 = 0)
      (hn : (BitVec.ofInt 64 n).toNat % 2 = 0) :
      (a + BitVec.ofInt 64 n).toNat % 2 = 0 := by
    rw [BitVec.toNat_add]
    omega
  cases r with
  | main => exact aligned
  | multiply child =>
    cases child with
    | main => exact next _ _ aligned (by decide)
    | add routine | double routine =>
      cases routine with
      | parent => exact next _ _ (next _ _ aligned (by decide)) (by decide)
      | field k =>
        cases k <;> exact signed _ _ (next _ _ (next _ _ aligned (by decide)) (by decide)) (by decide)
  | affine child =>
    cases child with
    | wrapper => exact next _ _ aligned (by decide)
    | leaf k =>
      cases k with
      | power => exact next _ _ (next _ _ aligned (by decide)) (by decide)
      | multiply => exact next _ _ (next _ _ (next _ _ aligned (by decide)) (by decide)) (by decide)

end Discv5.Init.RISCV64.KeyCall
