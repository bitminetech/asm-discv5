import ImportedProofs.Discv5ReseedX86_64.Spec
import ImportedProofs.Discv5ReseedX86_64.Prefix
import ImportedProofs.Discv5ReseedX86_64.Result

namespace Discv5.Reseed.X86_64
open X86 Crypto.Baseline Crypto.X86_64
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
set_option cbv.warning false

attribute [local irreducible] Mem.readSize Mem.writeSize

theorem setup_loaded (base destination : Val) (branch : UInt32) (s : Cpu)
    (authority : Authority) (entry : Entry base destination branch s authority) :
    WrapperLoaded base branch (setup s).mem := by
  have geo := geometry s entry.stackBelow
  intro i bound
  have code := caller_region_contains_offset _ entry.wrapperValid i bound
  change (wrapperRegion base).Contains (base + BitVec.ofNat 64 i) at code
  have outside := caller_outside_delta ⟨locals s, 152⟩ geo.localValid _
    (fun h => entry.stackWrapper _ ⟨geo.localInside.contained _ h, code⟩)
  rw [setup_memory s entry.live, payload_outside _ _ outside]
  exact entry.wrapperLoaded i bound

inductive RestoreOp where
  | add
  | pop (reg : GPR) (len : Nat)
  deriving DecidableEq

def RestoreOp.instr : RestoreOp → Instr
  | .add => deallocate
  | .pop reg len => restoreReg reg len

def RestoreOp.size : RestoreOp → Nat
  | .add => 104
  | .pop .. => 8

def RestoreOp.Valid : RestoreOp → Prop
  | .add => True
  | .pop r _ => r ≠ .rsp

def suffixOps : List RestoreOp :=
  [.add, .pop .r15 2, .pop .r14 2, .pop .r13 2, .pop .r12 2, .pop .rbp 1, .pop .rbx 1]

def suffixOffsets : Nat → List RestoreOp → List Nat
  | pc, [] => [pc]
  | pc, op :: rest => pc :: suffixOffsets (pc + op.instr.len) rest

def suffixEnd (pc : Nat) (ops : List RestoreOp) : Nat := ops.foldl (fun pc op => pc + op.instr.len) pc

def suffixSP (sp : Nat) (ops : List RestoreOp) : Nat := ops.foldl (fun sp op => sp + op.size) sp

theorem suffix_instructions : suffixOps.map RestoreOp.instr ++ [ret] = restoreInstructions := by cbv
theorem suffix_offsets : suffixOffsets 132 suffixOps = offsets.drop 30 := by decide
theorem suffix_end : suffixEnd 132 suffixOps = 146 := by decide
theorem suffix_stack : suffixSP 0 suffixOps = 152 := by decide

theorem suffix_valid : ∀ op ∈ suffixOps, op.Valid := by
  intro op h
  simp only [suffixOps,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [RestoreOp.Valid]

theorem suffixEnd_ge (pc : Nat) (ops : List RestoreOp) : pc ≤ suffixEnd pc ops := by
  induction ops generalizing pc with
  | nil => rfl
  | cons op ops ih =>
    exact Nat.le_trans (Nat.le_add_right _ _) (ih _)

theorem linked_suffix (a b c d : UInt8) :
    (offsets.drop 30).map (decode (linkedImage a b c d)) = restoreInstructions.map some := by cbv

theorem linked_suffix_decode (branch : UInt32) :
    (offsets.drop 30).map (decode (image branch)) = restoreInstructions.map some := by
  rw [linkedImage_of_branch, linked_suffix]

theorem RestoreOp.transition (op : RestoreOp) (s : Cpu) (valid : op.Valid) (live : s.ms = none) :
    let next := X86.step op.instr s
    next.ms = none ∧ next.rip = s.rip + BitVec.ofNat 64 op.instr.len ∧
      next.regs.get .rsp = s.regs.get .rsp + BitVec.ofNat 64 op.size ∧ next.mem = s.mem := by
  cases op with
  | add =>
    simp only [RestoreOp.instr, RestoreOp.size]
    rw [deallocate_step s live]
    simp [deallocate,live]
  | pop reg len =>
    change reg ≠ .rsp at valid
    simp only [RestoreOp.instr, RestoreOp.size]
    rw [pop_step s live reg valid]
    simp [restoreReg,live,valid]

end Discv5.Reseed.X86_64

namespace Discv5.Reseed.X86_64
open X86 Crypto.Baseline Crypto.X86_64

theorem arrayOfFn_partition (get : Fin (leftCount + rightCount) → α)
    (getLeft : Fin leftCount → α) (getRight : Fin rightCount → α)
    (left : ∀ (i : Nat) (h : i < leftCount), get ⟨i, by omega⟩ = getLeft ⟨i,h⟩)
    (right : ∀ (i : Nat) (below : i < leftCount + rightCount) (_ : leftCount ≤ i),
      get ⟨i,below⟩ = getRight ⟨i-leftCount, by omega⟩) :
    Array.ofFn get = Array.ofFn getLeft ++ Array.ofFn getRight := by
  apply Array.ext
  · simp
  · intro i original appended
    have bound : i < leftCount + rightCount := by simpa only [Array.size_ofFn] using original
    by_cases first : i < leftCount
    · have present : i < (Array.ofFn getLeft).size := Array.size_ofFn.symm ▸ first
      rw [Array.getElem_ofFn original, Array.getElem_append_left present, Array.getElem_ofFn present]
      exact left i first
    · have second : (Array.ofFn getLeft).size ≤ i := by rw [Array.size_ofFn]; omega
      rw [Array.getElem_ofFn original, Array.getElem_append_right second, Array.getElem_ofFn]
      simpa only [Array.size_ofFn] using right i bound (by omega)

theorem concat_bytes (s : Cpu) :
    (message s).bytes = ⟨keyBytes s ++ entropyBytes s⟩ := by
  apply congrArg ByteArray.mk
  apply arrayOfFn_partition (leftCount := 32) (rightCount := 32)
  · intro i h
    simp [sourceByte, h]
  · intro i valid h
    simp [sourceByte, show ¬ i < 32 by omega]

theorem digest_reference (s : Cpu) :
    EthLib.Base.packBytes (Crypto.Reference.sha256 (message s)).2 =
      EthLib.Cryptography.Hash.Sha256.Spec.hash ⟨keyBytes s ++ entropyBytes s⟩ := by
  have bound : (message s).bytes.size < 2^61 := by rw [message_size]; decide
  have matching := (Crypto.X86_64.sha256.equal.referenceAndSafety.1 (message s) bound).1
  unfold Crypto.Reference.MatchesFIPS at matching
  rwa [concat_bytes] at matching

end Discv5.Reseed.X86_64
