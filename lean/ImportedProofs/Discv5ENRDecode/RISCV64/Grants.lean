import ImportedProofs.Discv5ENRDecode.RISCV64.NativeStep
import ImportedProofs.Discv5ReseedRISCV64.ObservationGrant
import Proofs.AES128CTR.RISCV64Linked

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


variable {layout : TranslatedMemory} {m : RegisterMachine} {s : CPU} {n : Nat}

theorem LocalOp.permissions (op : LocalOp) (s : CPU) : SamePermission s (op.step s) := by
  intro p
  cases op with
  | common op => exact (op.permissions s p).symm
  | half | ori => rfl

def LocalOp.operands (op : LocalOp) (s : CPU) := (op.accesses s).drop 1

def wordImmediate : Crypto.AES128CTR.RISCV64.Op → Bool
  | .loadUnsignedWord _ _ off => (off.setWidth 12).signExtend 64 == off
  | _ => true

private theorem common_grant {op : Crypto.AES128CTR.RISCV64.Op}
    (valid : validAES op = true) (short : wordImmediate op = true)
    (data : VirtualData layout (setNextPC m (s.advance n).pc) s)
    (permissions : ∀ a ∈ op.accesses s, a.permitted s.mem = true) :
    ∀ a ∈ (op.accesses s).drop 1, ObservationGranted layout m s n a := by
  cases op with
  | core inner =>
    cases inner with
    | core cipher =>
      cases cipher with
      | core base =>
        cases base with
        | scalar i =>
          cases i with
          | mk op width =>
            have g : ∀ a ∈ op.accesses s, a.permitted s.mem = true :=
              fun a h => permissions a (List.mem_cons_of_mem _ h)
            change ∀ a ∈ op.accesses s, ObservationGranted layout m s n a
            cases op with
            | addi => exact fun _ h => nomatch h
            | _ => exact grantData valid data g
        | sub | lui | jal => exact fun _ h => nomatch h
      | addImmediateWord => exact fun _ h => nomatch h
    | mul | sltu => exact fun _ h => nomatch h
  | loadUnsignedWord d b off =>
    intro a h
    change a ∈ [Access.read (s.reg b + off) .word] at h
    obtain rfl := List.mem_singleton.mp h
    have p := permissions _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have eq : (off.setWidth 12).signExtend 64 = off := beq_iff_eq.mp short
    have g := data.load b (off.setWidth 12) .word
    rw [eq] at g
    exact ⟨p, (g p).2⟩
  | setIfZero | xorImmediate | branchNonnegative => exact fun _ h => nomatch h

def LocalOp.fits : LocalOp → Bool
  | .common op => wordImmediate op
  | .half _ _ imm => (imm+1).signExtend 64 == imm.signExtend 64 + 1
  | _ => true

theorem LocalOp.grant {op : LocalOp}
    (valid : op.valid = true) (fits : op.fits = true)
    (data : VirtualData layout (setNextPC m (s.advance n).pc) s)
    (permissions : ∀ a ∈ op.accesses s, a.permitted s.mem = true) :
    ∀ a ∈ op.operands s, ObservationGranted layout m s n a := by
  cases op with
  | common op => exact common_grant valid fits data permissions
  | ori => exact fun _ h => nomatch h
  | half d b imm =>
    intro a h
    have p := permissions a (List.mem_of_mem_drop h)
    simp only [operands, accesses, List.drop_succ_cons, List.drop_zero, List.mem_cons,
      List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact ⟨p, (data.load b imm .byte p).2⟩
    · have eq : (imm+1).signExtend 64 = imm.signExtend 64 + 1 := beq_iff_eq.mp fits
      have g := data.load b (imm+1) .byte
      rw [eq, ← BitVec.add_assoc] at g
      exact ⟨p, (g p).2⟩

end Discv5.ENRDecode.RISCV64
