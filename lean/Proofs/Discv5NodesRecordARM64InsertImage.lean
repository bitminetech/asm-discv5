import Proofs.Discv5NodesRecordARM64InsertFrame
import Proofs.Discv5NodeAddARM64Ambient

namespace Discv5.NodesRecord.InsertARM64
open Arm64 Discv5.Baseline Discv5.CandidateInsert.ARM64
open Discv5.NodeAdd.ARM64 (supportedInstruction supported_ambient supported_x18 ambient)
open Discv5.Bucket.ARM64 (read32_agrees)

set_option maxHeartbeats 4200000
set_option maxRecDepth 12000

def permitted (scalar : Bool) (i : Instr) : Bool :=
  supportedInstruction i && match i with
    | .str .X64 .. | .str .B8 .. => scalar
    | .str .. => false
    | _ => true

theorem permitted_mono {i : Instr} {a b : Bool} (ok : permitted a i = true)
    (h : a = true → b = true) : permitted b i = true := by
  cases a <;> cases b
  · exact ok
  · cases i <;> simp_all [permitted]
    case str sz _ _ => cases sz <;> simp_all
  · exact False.elim (Bool.false_ne_true (h rfl))
  · exact ok

theorem image_instruction {n : Nat} (positive : 0 < n) {a base pc : Address} {m : Memory}
    {i : Instr} (words : List (BitVec 32)) (mayStore : Fin n → Bool)
    (checked : ∀ j : Fin n, (decode words[j.val]!).any (permitted (mayStore j)) = true)
    (slot : ∀ j, mayStore j = true → storeSite base (a+BitVec.ofNat 64 (4*j.val)) = true)
    (loaded : ∀ j : Fin n, let q := a + BitVec.ofNat 64 (4*j.val)
      q.toNat % 4 = 0 ∧ m.canExec q 4 = true ∧ m.read32 q = words[j.val]!)
    (hit : Region.Contains ⟨a,4*n⟩ pc)
    (aligned : pc.toNat % 4 = 0) (decoded : decode (m.read32 pc) = some i) :
    permitted (storeSite base pc) i = true := by
  have align := (loaded ⟨0,positive⟩).1
  change (a+0#64).toNat % 4 = 0 at align
  rw [BitVec.add_zero] at align
  change a.toNat ≤ pc.toNat ∧ pc.toNat < a.toNat + 4*n at hit
  let j : Fin n := ⟨(pc.toNat-a.toNat)/4,by omega⟩
  have off : 4*j.val = pc.toNat-a.toNat := by dsimp only [j]; omega
  have eq : pc = a+BitVec.ofNat 64 (4*j.val) := by
    rw [off]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : pc.toNat-a.toNat < 2^64)]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  rw [eq,(loaded j).2.2] at decoded
  rw [eq]
  have h := checked j
  rw [decoded] at h
  exact permitted_mono h (slot j)

theorem loaded_instruction {s : State} {pc : Address} {i : Instr}
    (entry : Entry s) (hit : inCode s pc) (aligned : pc.toNat % 4 = 0)
    (decoded : decode (s.mem.read32 pc) = some i) :
    permitted (storeSite s.pc pc) i = true := by
  obtain ⟨r,member,inside⟩ := hit
  simp only [code,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · refine image_instruction (n := 73) (by decide) words (fun j => j.val == 56 || j.val == 62)
      (by decide +kernel) ?_ entry.callerImage inside aligned decoded
    intro j h
    simp only [Bool.or_eq_true,beq_iff_eq] at h
    rcases h with h | h <;> rw [h] <;> simp only [storeSite,Bool.or_eq_true,beq_iff_eq]
    · exact .inl (.inl (.inl rfl))
    · exact .inl (.inl (.inr rfl))
  · exact image_instruction (n := 11) (by decide) Model.ByteEqual.Image.arm64Words (fun _ => false)
      (by decide +kernel) (fun _ h => by contradiction) (fun j => entry.equalImage j.val j.isLt)
      inside aligned decoded
  · exact image_instruction (n := 33) (by decide) CandidateFind.Image.arm64Words (fun _ => false)
      (by decide +kernel) (fun _ h => by contradiction) entry.findImage inside aligned decoded
  · exact image_instruction (n := 17) (by decide) Model.Closer.Image.arm64Words (fun _ => false)
      (by decide +kernel) (fun _ h => by contradiction) entry.closerImage inside aligned decoded
  · refine image_instruction (n := 12) (by decide) Copy.ARM64.words (fun j => j.val == 3 || j.val == 8)
      (by decide +kernel) ?_ entry.copyImage inside aligned decoded
    intro j h
    simp only [Bool.or_eq_true,beq_iff_eq] at h
    rcases h with h | h <;> simp [storeSite,h]

end Discv5.NodesRecord.InsertARM64
