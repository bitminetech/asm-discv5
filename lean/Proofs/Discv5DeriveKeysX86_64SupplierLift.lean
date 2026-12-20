import Proofs.Discv5DeriveKeysX86_64SupplierAdmission

namespace Discv5.DeriveKeys.X86_64
open X86
open Crypto.Baseline (Region Authority)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)
open Crypto.Secp256k1.ECDH.X86_64 (Initial Placement LiftRequirements modulusTable
  exponentTable sevenTable inputBuffer peerInput borrowScope liftBase)
open Crypto.Secp256k1.ModPow.X86_64 (Readable)
open Crypto.Secp256k1.LiftX.X86_64 (linkOffset targetOffset)
open Crypto.X86_64 (byteView_read64)
set_option maxHeartbeats 4400000
set_option maxRecDepth 28000

private theorem readPart {r : Region} {a : Authority}
    (h : Crypto.P256.PointLoad.X86_64.Readable a r) (off n : Nat) (fits : off + n ≤ r.bytes) :
    Readable (regionSlice r off n) a :=
  ⟨regionSlice_valid _ _ _ h.valid fits,
    fun p hit => h.grant p (regionSlice_inside _ _ _ h.valid fits p hit)⟩

private theorem apartPart {r work : Region} (h : work.Disjoint r) (ok : r.Valid)
    (off n : Nat) (fit : off + n ≤ r.bytes) : work.Disjoint (regionSlice r off n) :=
  fun p hit => h p ⟨hit.1,regionSlice_inside _ _ _ ok fit _ hit.2⟩

private theorem linkBound : ∀ i, 3792 + linkOffset i ≤
    Crypto.Secp256k1.ECDHImage.X86_64.affineTarget + 0x1600 := by decide +kernel

private theorem targetBound : ∀ i, 3792 + targetOffset i ≤
    Crypto.Secp256k1.ECDHImage.X86_64.affineTarget + 0x1600 := by decide +kernel

variable {layout : LinkLayout} {s u : Cpu} {a : Authority}

theorem AtECDH.lift (e : AtECDH layout s u) (h : Layout s) (image : ECDHImage layout s)
    (first : Initial u.rip (restrict (borrowScope u.rip u) a) u)
    (place : Placement u.rip (restrict (borrowScope u.rip u) a) u) :
    LiftRequirements u.rip (restrict (borrowScope u.rip u) a) u := by
  have valid : (linked u).Valid := e.region.symm ▸ image.valid
  have tab := e.constants image
  let pool := Crypto.Secp256k1.ECDH.X86_64.constants u.rip
  have p : modulusTable u.rip = regionSlice pool 0 104 := by
    change (⟨u.rip + 3792#64 + 4952#64,104⟩ : Region) = ⟨u.rip + 0x2228#64 + 0#64,104⟩
    rw [BitVec.add_assoc,BitVec.add_zero]
    rfl
  have seven : sevenTable u.rip = regionSlice pool 304 32 := by
    change (⟨u.rip + 3792#64 + 5256#64,32⟩ : Region) = ⟨u.rip + 0x2228#64 + 304#64,32⟩
    rw [BitVec.add_assoc,BitVec.add_assoc]
    rfl
  have exponent : exponentTable u.rip = regionSlice pool 368 32 := by
    change (⟨u.rip + 3792#64 + 5320#64,32⟩ : Region) = ⟨u.rip + 0x2228#64 + 368#64,32⟩
    rw [BitVec.add_assoc,BitVec.add_assoc]
    rfl
  refine ⟨place.stackAvailable,place.aligned,place.canonicalCode 3792 (by decide),
    place.canonicalCode 39 (by decide),?_,?_,?_,?_,⟨first.peerRead.valid,first.peerRead.grant⟩,
    ⟨first.stackRead.valid,first.stackRead.grant⟩,⟨first.stackWrite.valid,first.stackWrite.grant⟩,
    ?_,?_,?_,?_,first.framePeer,?_,?_,first.code,
    fun i => ⟨(first.executable i).code,(first.executable i).separate⟩,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold Crypto.Secp256k1.LiftX.X86_64.powerBase liftBase
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact place.canonicalCode _ (by decide)
  · intro i
    unfold liftBase
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact place.canonicalCode _ (linkBound i)
  · intro i
    unfold liftBase
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact place.canonicalCode _ (targetBound i)
  · rw [inputBuffer,peerInput,e.publicKey]
    exact h.buffersValid.align.2.1
  · rw [p];exact readPart first.tableRead 0 104 (by change 104 ≤ 400;decide)
  · rw [exponent];exact readPart first.tableRead 368 32 (by change 368 + 32 ≤ 400;decide)
  · rw [seven];exact readPart first.tableRead 304 32 (by change 304 + 32 ≤ 400;decide)
  · rw [seven];exact apartPart first.frameTable first.tableRead.valid 304 32 (by change 304 + 32 ≤ 400;decide)
  · rw [p];exact apartPart first.frameTable first.tableRead.valid 0 104 (by change 104 ≤ 400;decide)
  · rw [exponent];exact apartPart first.frameTable first.tableRead.valid 368 32 (by change 368 + 32 ≤ 400;decide)
  · exact (routineBound_of_valid (s := u) valid (.lift .power)).1
  · exact (routineBound_of_valid (s := u) valid (.lift (.field .mul))).1
  · rw [p,limb_view];simp only [regionSlice,BitVec.add_zero]
    exact tab.modulus
  · rw [p,byteView_read64];simp only [pool,regionSlice,Crypto.Secp256k1.ECDH.X86_64.constants,BitVec.add_zero]
    rw [tab.inverse];rfl
  · rw [p,limb_view];simp only [pool,regionSlice,Crypto.Secp256k1.ECDH.X86_64.constants,BitVec.add_zero]
    rw [tab.one];decide +kernel
  · rw [p,limb_view];simp only [pool,regionSlice,Crypto.Secp256k1.ECDH.X86_64.constants,BitVec.add_zero]
    rw [tab.r2];decide +kernel
  · rw [seven,limb_view];exact tab.seven
  · rw [exponent,limb_view];exact tab.squareExponent

end Discv5.DeriveKeys.X86_64
