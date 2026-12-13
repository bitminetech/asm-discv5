import ImportedProofs.Secp256k1PointAdd.RISCV64.Functional
import Proofs.AES128CTR.RISCV64PublicFragment

namespace Discv5.Imported.Secp256k1PointAdd.RISCV64

open Secp256k1PointDouble (Point FieldElement prime montgomeryPoint montgomeryDecode
  prime_positive prime_le_radix residue_reduced b3_reduced b3_decodes montgomery_residue Valid)

set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

open Crypto.RISCV64 (CPU Reg Access)
open Crypto.X25519.Invert.RISCV64 (Op execute observations)
open Crypto.Poly1305.RISCV64 (PublicFlow)

private def aesOp : Op → Crypto.AES128CTR.RISCV64.Op
  | .core op => op
  | .shiftRight .. => Crypto.AES128CTR.RISCV64.aesCall 0

theorem observations_map (ops : List Crypto.AES128CTR.RISCV64.Op) (s : CPU) :
    observations (ops.map Op.core) s = Crypto.AES128CTR.RISCV64.observations ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons op rest ih => exact congrArg (List.cons (op.accesses s)) (ih (op.step s))

structure SamePublic (s t : CPU) : Prop where
  pc : s.pc = t.pc
  stack : s.reg 2 = t.reg 2
  input : s.reg 11 = t.reg 11
  second : s.reg 12 = t.reg 12
  output : s.reg 10 = t.reg 10
  returnAddr : s.reg 1 = t.reg 1

theorem entry_public {s t : CPU} (same : SamePublic s t) :
    observations entry s = observations entry t := by
  have shape : (entry.map aesOp).map Op.core = entry := by decide +kernel
  have check : (Crypto.AES128CTR.RISCV64.publicPath (entry.map aesOp) [1#5, 2#5, 10#5, 11#5, 12#5]).isSome = true := by decide +kernel
  rw [← shape, observations_map, observations_map]
  cases path : Crypto.AES128CTR.RISCV64.publicPath (entry.map aesOp) [1#5, 2#5, 10#5, 11#5, 12#5] with
  | none => simp [path] at check
  | some after =>
    refine (Crypto.AES128CTR.RISCV64.public_path path ⟨same.pc, ?_⟩).1
    intro r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    exacts [same.returnAddr, same.stack, same.output, same.input, same.second]

def leavePrefix := leave.take (leave.length - 1)

theorem leave_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2) (dst : s.reg 9 = t.reg 9) :
    observations leave s = observations leave t := by
  let ret := Crypto.X25519.Invert.RISCV64.scalar .ret 2
  have shape : (leavePrefix.map aesOp ++ [aesOp ret]).map Op.core = leave := by decide +kernel
  have check : (Crypto.AES128CTR.RISCV64.publicPath (leavePrefix.map aesOp) [2, 9]).isSome = true := by decide +kernel
  rw [← shape, observations_map, observations_map]
  refine Crypto.AES128CTR.RISCV64.public_final_fetch check ⟨pc, ?_⟩ (fun _ => rfl)
  intro r member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  exacts [sp, dst]

theorem call_public {s t : CPU} {stage : Stage} {off : Nat} (hit : (stage, off) ∈ stageSites)
    (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2) (b3 : s.reg 26 = t.reg 26)
    (modulus : s.reg 27 = t.reg 27) :
    observations (arguments stage ++ [branch stage off]) s =
      observations (arguments stage ++ [branch stage off]) t := by
  have checked : stageSites.all (fun (st, atOff) =>
      let pre := arguments st ++ [branch st atOff]
      decide ((pre.map aesOp).map Op.core = pre) &&
      (Crypto.AES128CTR.RISCV64.publicPath (pre.map aesOp) [2#5, 26#5, 27#5]).isSome) = true := by decide +kernel
  have cert := List.all_eq_true.mp checked _ hit
  simp only [Bool.and_eq_true, decide_eq_true_eq] at cert
  rw [← cert.1, observations_map, observations_map]
  cases path : Crypto.AES128CTR.RISCV64.publicPath ((arguments stage ++ [branch stage off]).map aesOp) [2#5, 26#5, 27#5] with
  | none =>
    rw [path] at cert
    exact (Bool.noConfusion cert.2)
  | some next =>
    refine (Crypto.AES128CTR.RISCV64.public_path path ⟨pc, ?_⟩).1
    intro r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    exacts [sp, b3, modulus]

end Discv5.Imported.Secp256k1PointAdd.RISCV64
