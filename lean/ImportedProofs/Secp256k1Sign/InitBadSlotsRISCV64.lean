import ImportedProofs.Secp256k1Sign.InitBadFrontRISCV64

namespace Discv5.Init.RISCV64.Example

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RISCV64.UserRAM
open Discv5.Reseed.RISCV64 (VirtualState PeerPlatform)
open Crypto.Secp256k1.PublicKey.RISCV64 (Image imagesAt codeRegion)
open RecordBuild.Change (window)

set_option maxRecDepth 58000
set_option maxHeartbeats 5200000

open Discv5.Reseed.RISCV64 (SamePermission projected_permissions projectedMemory)
variable {s t : CPU} {m n : RegisterMachine} {e : Edge} {r : Block} {xs : History} {ys : Callees}

def Slot (q : Addr) := 917504 ≤ q.toNat ∧ q.toNat < 917608

def Slots (mem : Memory) := ∀ q, Slot q →
    mem.rawPerm q = some ⟨true,true,false,false,true⟩

theorem slots : Slots cpu.mem := by
  intro q h
  unfold Slot at h
  have low : q.toNat < total := by unfold total; omega
  simp [cpu,Discv5.RISCV64.UserRAM.start,memory,Arm64.Memory.rawPerm,low,
    show q.toNat < 1048576 by omega,show ¬1048576 ≤ q.toNat by omega]

theorem Slots.byte {mem : Memory} (h : Slots mem) (a : Addr) (v : BitVec 8) :
    Slots (mem.write8 a v) := by
  intro q hq
  specialize h q hq
  by_cases eq : q = a
  · subst a
    simp only [Arm64.Memory.write8,Arm64.Memory.rawPerm,if_true] at *
    rw [h]
  · simpa only [Arm64.Memory.rawPerm,Arm64.Memory.write8,if_neg eq] using h

theorem Slots.word {mem : Memory} (h : Slots mem) (a v : Addr) :
    Slots (Width.double.store mem a v) :=
  ((((((((h.byte _ _).byte _ _).byte _ _).byte _ _).byte _ _).byte _ _).byte _ _).byte _ _)

theorem saved : Slots (startCPU cpu).mem := by
  rw [startCPU,(open_frame cpu).memory,saveFrame]
  have keep (rs : List (Reg × Nat)) (mem : Memory) (h : Slots mem) :
      Slots (rs.foldl (fun mem (r,i) => Width.double.store mem (frameSP cpu + BitVec.ofNat 64 (i*8))
        (cpu.reg r)) mem) := by
    induction rs generalizing mem with
    | nil => exact h
    | cons _ _ ih => exact ih _ (h.word _ _)
  exact keep _ _ slots

theorem Slots.region {mem : Memory} (h : Slots mem) (q : Addr) (k : Nat)
    (lo : 917504 ≤ q.toNat) (hi : q.toNat + k ≤ 917608) :
    mem.canRead q k = true ∧ mem.canWrite q k = true := by
  unfold Arm64.Memory.canRead Arm64.Memory.canWrite
  induction k generalizing q with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    have pos : (q + 1#64).toNat = q.toNat + 1 := by
      rw [BitVec.toNat_add_of_lt (by rw [BitVec.toNat_ofNat]; omega)]
      rfl
    obtain ⟨read,write⟩ := ih (q+1#64) (by omega) (by omega)
    have raw := h q ⟨lo,by omega⟩
    have access : mem.perm q = some ⟨true,true,false,false,true⟩ ∧ mem.isLazyFree q = false := by
      unfold Arm64.Memory.rawPerm at raw
      unfold Arm64.Memory.perm Arm64.Memory.isLazyFree
      cases cell : mem.cells q with
      | none => rw [cell] at raw; contradiction
      | some pair =>
        obtain ⟨p,v⟩ := pair
        rw [cell] at raw
        change p = _ at raw
        rw [raw]
        exact ⟨rfl,rfl⟩
    simp only [Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree,access.1,access.2,write]
    exact ⟨read,rfl⟩

theorem stage_data : AccessAt args cpu (.args .stage) := by
  change Allowed cpu (.args .stage)
  intro a ha
  obtain ⟨⟨reg,i⟩,member,rfl⟩ := List.mem_map.mp ha
  have bound : i < 13 :=
    (show ∀ x ∈ savedRegs, x.2 < 13 by decide +kernel) _ member
  let q := 917504#64 + BitVec.ofNat 64 (i*8)
  have pos : q.toNat = 917504 + i*8 := location (by omega)
  change (q.toNat % 8 == 0 && cpu.mem.canWrite q 8) = true
  simp only [Bool.and_eq_true,beq_iff_eq]
  exact ⟨by omega,(slots.region q 8 (by omega) (by omega)).2⟩

theorem exit_data (h : Slots s.mem) (sp : s.reg 2 = 917504) : AccessAt args s .exit := by
  change Allowed s .exit
  intro a ha
  obtain ⟨⟨reg,i⟩,member,rfl⟩ := List.mem_map.mp ha
  have bound : i < 13 :=
    (show ∀ x ∈ savedRegs, x.2 < 13 by decide +kernel) _ member
  let q := 917504#64 + BitVec.ofNat 64 (i*8)
  have pos : q.toNat = 917504 + i*8 := location (by omega)
  dsimp only
  rw [sp]
  change (q.toNat % 8 == 0 && s.mem.canRead q 8) = true
  simp only [Bool.and_eq_true,beq_iff_eq]
  exact ⟨by omega,(h.region q 8 (by omega) (by omega)).1⟩

end Discv5.Init.RISCV64.Example
