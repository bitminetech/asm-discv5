import ImportedProofs.Discv5PacketEncode.Frame

namespace Discv5.PacketEncode
open EthLibPacket.Networking.Discv5 EthLibPacket.Cryptography
open EthLibPacket.Cryptography.Aes

set_option maxHeartbeats 800000

open Crypto.Baseline (Region Address)

namespace Frame

/-- AES calls run sequentially and share area zero. They never borrow
    descriptor slots or the saved-register area as part of their stack. -/
def location (f : Frame) : Fin 8 → Nat × Nat
  | 0 => (0,f.gcmSize)
  | 1 => (f.gcmSize,f.linkSize)
  | 2 => (f.listStart,520)
  | 3 => (f.listStart+520,520)
  | 4 => (f.listStart+1040,1304)
  | 5 => (f.listStart+2344,if f.isa = .x86_64 then 24 else 0)
  | 6 => match f.isa with
    | .arm64 => (3888,96)
    | .x86_64 => (3920,48)
    | .riscv64 => (1600,112)
  | 7 => (f.depth,f.linkSize)

def area (f : Frame) (j : Fin 8) := f.slot (f.location j).1 (f.location j).2

theorem areas (f : Frame) :
    f.area 0 = f.gcm ∧ f.area 1 = f.childLink ∧ f.area 2 = f.plain ∧ f.area 3 = f.masked ∧
    f.area 4 = f.ciphertext ∧ f.area 5 = f.metadata ∧ f.area 6 = f.saved ∧ f.area 7 = f.parentLink := by
  cases f with | mk arch _ => cases arch <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private def fits (f : Frame) (j : Fin 8) : Prop :=
  (f.location j).1 ≤ f.depth ∧
  (f.location j).1 + (f.location j).2 ≤ f.depth + f.linkSize ∧
  (f.location j).1 % 8 = 0

private def apart (f : Frame) (j k : Fin 8) : Prop :=
  (f.location j).1 + (f.location j).2 ≤ (f.location k).1 ∨
  (f.location k).1 + (f.location k).2 ≤ (f.location j).1

private instance (f : Frame) (j : Fin 8) : Decidable (fits f j) := by unfold fits; infer_instance
private instance (f : Frame) (j k : Fin 8) : Decidable (apart f j k) := by unfold apart; infer_instance

private theorem geometry (f : Frame) (j : Fin 8) : fits f j ∧
    ∀ k : Fin 8, j ≠ k → apart f j k := by
  cases f with
  | mk arch sp =>
    change fits ⟨arch,0⟩ j ∧ ∀ k : Fin 8, j ≠ k → apart ⟨arch,0⟩ j k
    cases arch <;> revert j <;> decide +kernel

variable {f : Frame}

theorem Valid.area_address (v : Valid f) (j : Fin 8) :
    (f.area j).base.toNat = f.low.toNat + (f.location j).1 ∧ (f.area j).Valid ∧
    (∀ a, (f.area j).Contains a → f.stack.Contains a) := by
  obtain ⟨le,bound,_⟩ := (geometry f j).1
  by_cases strict : (f.location j).1 < f.stack.bytes
  · exact v.slice bound strict
  · have top := v.low_address
    have span := v.upper
    have max : f.sp.toNat < 2^64 := f.sp.isLt
    change ¬(f.location j).1 < f.depth + f.linkSize at strict
    have endSlot : (f.location j).2 = 0 := by omega
    have start : (f.area j).base.toNat = f.low.toNat + (f.location j).1 := by
      simp only [area,slot,BitVec.toNat_add,BitVec.toNat_ofNat]
      omega
    refine ⟨start,?_,?_⟩
    · rw [Region.Valid,start]
      change f.low.toNat + (f.location j).1 + (f.location j).2 ≤ _
      omega
    · intro a ha
      simp only [Region.Contains,area,slot,endSlot,Nat.add_zero] at ha
      omega

theorem Valid.area_aligned (v : Valid f) (j : Fin 8) :
    (f.area j).base.toNat % 8 = 0 := by
  rw [(v.area_address j).1]
  have off := (geometry f j).1.2.2
  have top := v.low_address
  have align := v.aligned
  cases h : f.isa <;> simp only [depth,linkSize,h,↓reduceIte,reduceCtorEq] at * <;> omega

theorem Valid.area_disjoint (v : Valid f) {j k : Fin 8} (ne : j ≠ k) :
    (f.area j).Disjoint (f.area k) := by
  have bound := (geometry f j).2 k ne
  unfold apart at bound
  intro addr hit
  rw [Region.Contains,Region.Contains,(v.area_address j).1,(v.area_address k).1] at hit
  have len (i : Fin 8) : (f.area i).bytes = (f.location i).2 := rfl
  rw [len,len] at hit
  omega

theorem Valid.ctr_inside (v : Valid f) :
    f.ctr.Valid ∧ (∀ a, f.ctr.Contains a → f.gcm.Contains a ∨ f.childLink.Contains a) := by
  have sub := (partition f).2.1
  have top := v.call_alignment.2.2.1
  have space : f.childSP.toNat < 2^64 := f.childSP.isLt
  have upper := v.upper
  have lenBound := (partition f).1
  have origin := v.low_address
  have shift : f.gcmSize - f.ctrDepth < 2^64 := by omega
  have addr : f.ctr.base.toNat = f.low.toNat + (f.gcmSize - f.ctrDepth) := by
    simp only [ctr,slot,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt shift]
    omega
  have same : f.gcm.base = f.low := by simp [gcm,slot]
  constructor
  · rw [Region.Valid,addr]
    change f.low.toNat + (f.gcmSize - f.ctrDepth) + (f.ctrDepth + f.linkSize) ≤ _
    omega
  · intro a h
    rw [Region.Contains,addr] at h
    rw [Region.Contains,same,Region.Contains,v.callee_slots.2.2]
    have len : f.ctr.bytes = f.ctrDepth + f.linkSize := rfl
    have full : f.gcm.bytes = f.gcmSize := rfl
    have link : f.childLink.bytes = f.linkSize := rfl
    omega

end Frame

end Discv5.PacketEncode
