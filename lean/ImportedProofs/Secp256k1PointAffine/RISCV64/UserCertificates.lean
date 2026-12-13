import ImportedProofs.Secp256k1PointAffine.RISCV64.UserDecode.Wrapper00
import ImportedProofs.Secp256k1PointAffine.RISCV64.UserDecode.Wrapper01
import ImportedProofs.Secp256k1PointAffine.RISCV64.UserDecode.Wrapper02
import ImportedProofs.Secp256k1PointAffine.RISCV64.UserDecode.Wrapper03
import ImportedProofs.Secp256k1PointAffine.RISCV64.UserDecode.Power00
import ImportedProofs.Secp256k1PointAffine.RISCV64.UserDecode.Power01
import ImportedProofs.Secp256k1PointAffine.RISCV64.UserDecode.Power02
import ImportedProofs.Secp256k1PointAffine.RISCV64.UserDecode.Power03
import ImportedProofs.Secp256k1PointAffine.RISCV64.UserDecode.Product00
import ImportedProofs.Secp256k1PointAffine.RISCV64.UserDecode.Product01
import ImportedProofs.Secp256k1PointAffine.RISCV64.UserDecode.Product02
import ImportedProofs.Secp256k1PointAffine.RISCV64.UserDecode.Product03
import ImportedProofs.Secp256k1PointAffine.RISCV64.UserDecode.Product04
import ImportedProofs.Secp256k1PointAffine.RISCV64.UserDecode.Product05
import ImportedProofs.Secp256k1PointAffine.RISCV64.UserDecode.Product06
import ImportedProofs.Secp256k1PointAffine.RISCV64.UserDecode.Product07
import ImportedProofs.Secp256k1PointAffine.RISCV64.UserDecode.Product08
import ImportedProofs.Secp256k1PointAffine.RISCV64.UserDecode.Product09
import ImportedProofs.Secp256k1PointAffine.RISCV64.UserDecode.Product10
import ImportedProofs.Secp256k1PointAffine.RISCV64.UserDecode.Product11
import ImportedProofs.Secp256k1PointAffine.RISCV64.UserDecode.Product12
import ImportedProofs.Secp256k1PointAffine.RISCV64.UserDecode.Product13
import ImportedProofs.Secp256k1PointAffine.RISCV64.UserDecode.Product14
import ImportedProofs.Secp256k1PointAffine.RISCV64.UserDecode.Product15
import ImportedProofs.Secp256k1PointAffine.RISCV64.UserDecode.Product16
import ImportedProofs.Secp256k1PointAffine.RISCV64.UserDecode.Product17
import ImportedProofs.Secp256k1PointAffine.RISCV64.UserDecode.Product18
import ImportedProofs.Secp256k1PointAffine.RISCV64.UserDecode.Product19


namespace Discv5.Imported.Secp256k1PointAffine.RISCV64

open Crypto.RISCV64.SailPort Discv5.Reseed.RISCV64
open Crypto.X25519.Invert.RISCV64 (callerInstruction valid)
open Crypto.RISCV64 (Addr)

set_option maxRecDepth 100000
set_option maxHeartbeats 25000000

private theorem wrapper_certificates (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (bound : i < ((familyAt 0).bytes .wrapper).length) :
    ChunkImageDecodeAt callerInstruction ((familyAt 0).decoder .wrapper)
      ((familyAt 0).bytes .wrapper) m i := by
  have total : ((familyAt 0).bytes .wrapper).length = 64 := by decide +kernel
  rw [total] at bound
  by_cases i < 20 <;> try
    exact Wrapper00Decode m profile i (by
      simp only [Wrapper00Indexes, List.mem_cons, List.not_mem_nil]
      omega)
  by_cases i < 40 <;> try
    exact Wrapper01Decode m profile i (by
      simp only [Wrapper01Indexes, List.mem_cons, List.not_mem_nil]
      omega)
  by_cases i < 60 <;> try
    exact Wrapper02Decode m profile i (by
      simp only [Wrapper02Indexes, List.mem_cons, List.not_mem_nil]
      omega)
  exact Wrapper03Decode m profile i (by
    simp only [Wrapper03Indexes, List.mem_cons, List.not_mem_nil]
    omega)

private theorem power_certificates (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (bound : i < ((familyAt 0).bytes .exponentiate).length) :
    ChunkImageDecodeAt callerInstruction ((familyAt 0).decoder .exponentiate)
      ((familyAt 0).bytes .exponentiate) m i := by
  have total : ((familyAt 0).bytes .exponentiate).length = 76 := by decide +kernel
  rw [total] at bound
  by_cases i < 20 <;> try
    exact Power00Decode m profile i (by
      simp only [Power00Indexes, List.mem_cons, List.not_mem_nil]
      omega)
  by_cases i < 40 <;> try
    exact Power01Decode m profile i (by
      simp only [Power01Indexes, List.mem_cons, List.not_mem_nil]
      omega)
  by_cases i < 60 <;> try
    exact Power02Decode m profile i (by
      simp only [Power02Indexes, List.mem_cons, List.not_mem_nil]
      omega)
  exact Power03Decode m profile i (by
    simp only [Power03Indexes, List.mem_cons, List.not_mem_nil]
    omega)

private theorem product_certificates (m : RegisterMachine) (profile : UserDecodeProfile m)
    (i : Nat) (bound : i < ((familyAt 0).bytes .multiply).length) :
    ChunkImageDecodeAt callerInstruction ((familyAt 0).decoder .multiply)
      ((familyAt 0).bytes .multiply) m i := by
  have total : ((familyAt 0).bytes .multiply).length = 395 := by decide +kernel
  rw [total] at bound
  by_cases i < 20 <;> try
    exact Product00Decode m profile i (by
      simp only [Product00Indexes, List.mem_cons, List.not_mem_nil]
      omega)
  by_cases i < 40 <;> try
    exact Product01Decode m profile i (by
      simp only [Product01Indexes, List.mem_cons, List.not_mem_nil]
      omega)
  by_cases i < 60 <;> try
    exact Product02Decode m profile i (by
      simp only [Product02Indexes, List.mem_cons, List.not_mem_nil]
      omega)
  by_cases i < 80 <;> try
    exact Product03Decode m profile i (by
      simp only [Product03Indexes, List.mem_cons, List.not_mem_nil]
      omega)
  by_cases i < 100 <;> try
    exact Product04Decode m profile i (by
      simp only [Product04Indexes, List.mem_cons, List.not_mem_nil]
      omega)
  by_cases i < 120 <;> try
    exact Product05Decode m profile i (by
      simp only [Product05Indexes, List.mem_cons, List.not_mem_nil]
      omega)
  by_cases i < 140 <;> try
    exact Product06Decode m profile i (by
      simp only [Product06Indexes, List.mem_cons, List.not_mem_nil]
      omega)
  by_cases i < 160 <;> try
    exact Product07Decode m profile i (by
      simp only [Product07Indexes, List.mem_cons, List.not_mem_nil]
      omega)
  by_cases i < 180 <;> try
    exact Product08Decode m profile i (by
      simp only [Product08Indexes, List.mem_cons, List.not_mem_nil]
      omega)
  by_cases i < 200 <;> try
    exact Product09Decode m profile i (by
      simp only [Product09Indexes, List.mem_cons, List.not_mem_nil]
      omega)
  by_cases i < 220 <;> try
    exact Product10Decode m profile i (by
      simp only [Product10Indexes, List.mem_cons, List.not_mem_nil]
      omega)
  by_cases i < 240 <;> try
    exact Product11Decode m profile i (by
      simp only [Product11Indexes, List.mem_cons, List.not_mem_nil]
      omega)
  by_cases i < 260 <;> try
    exact Product12Decode m profile i (by
      simp only [Product12Indexes, List.mem_cons, List.not_mem_nil]
      omega)
  by_cases i < 280 <;> try
    exact Product13Decode m profile i (by
      simp only [Product13Indexes, List.mem_cons, List.not_mem_nil]
      omega)
  by_cases i < 300 <;> try
    exact Product14Decode m profile i (by
      simp only [Product14Indexes, List.mem_cons, List.not_mem_nil]
      omega)
  by_cases i < 320 <;> try
    exact Product15Decode m profile i (by
      simp only [Product15Indexes, List.mem_cons, List.not_mem_nil]
      omega)
  by_cases i < 340 <;> try
    exact Product16Decode m profile i (by
      simp only [Product16Indexes, List.mem_cons, List.not_mem_nil]
      omega)
  by_cases i < 360 <;> try
    exact Product17Decode m profile i (by
      simp only [Product17Indexes, List.mem_cons, List.not_mem_nil]
      omega)
  by_cases i < 380 <;> try
    exact Product18Decode m profile i (by
      simp only [Product18Indexes, List.mem_cons, List.not_mem_nil]
      omega)
  exact Product19Decode m profile i (by
    simp only [Product19Indexes, List.mem_cons, List.not_mem_nil]
    omega)


private theorem packed_images (r : Image) :
    ((familyAt 0).bytes r).all (fun chunk =>
      @decide (ChunkPacked chunk) (by unfold ChunkPacked; infer_instance)) = true := by
  cases r <;> decide +kernel

private theorem valid_images (r : Image) :
    ((familyAt 0).bytes r).all (fun chunk => (((familyAt 0).decoder r chunk).any valid)) = true := by
  cases r <;> decide +kernel

theorem affine_user_certificates (base : Addr) : UserCertificates (familyAt base) where
  packed r chunk member := by
    have h : chunk ∈ (familyAt 0).bytes r := by cases r <;> exact member
    exact @of_decide_eq_true (ChunkPacked chunk) (by unfold ChunkPacked; infer_instance)
      (List.all_eq_true.mp (packed_images r) chunk h)
  valid r chunk op member decoded := by
    have h : chunk ∈ (familyAt 0).bytes r := by cases r <;> exact member
    have d : (familyAt 0).decoder r chunk = some op := by cases r <;> exact decoded
    simpa only [d, Option.any_some] using List.all_eq_true.mp (valid_images r) chunk h
  decoder r m profile i := by
    cases r
    · exact wrapper_certificates m profile i
    · exact power_certificates m profile i
    · exact product_certificates m profile i

end Discv5.Imported.Secp256k1PointAffine.RISCV64
