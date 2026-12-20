import ImportedProofs.Secp256k1Sign.RecordCopiesRISCV64

namespace Discv5.RecordBuild.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort

set_option maxRecDepth 36000
set_option maxHeartbeats 2800000

open Discv5.Reseed.RISCV64 (fetchGranules)

variable {s : CPU} {l : LinkLayout} {n : Nat}

private theorem basic_step (i : Instruction) (s : CPU) : (ordinary i).step s = i.step s := rfl

private theorem diff_step (s : CPU) :
    Crypto.AES128CTR.RISCV64.Op.step (.core (.core (.core (.sub 11 10 5)))) s =
      (s.advance 4).put 11 (s.reg 10 - s.reg 5) := rfl

def digestArgs : List (Nat × StepOp) :=
  [(0x86,ordinary ⟨.addi 5 2 1520,4⟩),
   (0x8a,.core (.core (.core (.sub 11 10 5)))),
   (0x8e,ordinary ⟨.addi 10 2 1520,4⟩),
   (0x92,ordinary ⟨.addi 12 2 1888,4⟩),
   (0x96,ordinary ⟨.addi 13 0 1,2⟩)]

theorem digest_decode (l : LinkLayout) :
    (slice l 45 5).map projectAt = digestArgs.map expectedAt := by
  cases l <;> rfl

theorem digest_args (code : CallerCode l s) (pc : s.pc = linkedAddress l + 0x86)
    (cursor : s.reg 10 = s.reg 2 + 1520 + BitVec.ofNat 64 n) :
    let t := execute digestArgs s
    LogicalLocalPath l (linkedAddress l) s (slice l 45 5) t ∧
      t.pc = linkedAddress l + BitVec.ofNat 64 (callSite l .digest).offset ∧
      t.mem = s.mem ∧ t.reg 2 = s.reg 2 ∧ t.reg 9 = s.reg 9 ∧ t.reg 18 = s.reg 18 ∧
      t.reg 10 = s.reg 2 + 1520 ∧ t.reg 11 = BitVec.ofNat 64 n ∧
      t.reg 12 = s.reg 2 + 1888 ∧ t.reg 13 = 1 := by
  have ready : Follows (linkedAddress l) digestArgs s := by
    refine ⟨pc,.inl rfl, ?_,.inl rfl, ?_,.inl rfl, ?_,.inl rfl, ?_,.inl rfl,trivial⟩
    · change s.pc + 4 = _
      simp [pc,BitVec.add_assoc]
    · change s.pc + 4 + 4 = _
      simp [pc,BitVec.add_assoc]
    · change s.pc + 4 + 4 + 4 = _
      simp [pc,BitVec.add_assoc]
    · change s.pc + 4 + 4 + 4 + 4 = _
      simp [pc,BitVec.add_assoc]
  refine ⟨follow_slice code (digest_decode l) ready,?_,rfl,?_⟩
  · change s.pc + 4 + 4 + 4 + 4 + 2 = linkedAddress l + 0x98
    simp [pc,BitVec.add_assoc]
  · simp only [execute,digestArgs,List.foldl_cons,List.foldl_nil,basic_step,diff_step]
    simp (config := {decide := true}) [Instruction.step,CPU.advance,CPU.put,CPU.reg] at cursor ⊢
    rw [cursor];bv_omega

theorem digest_events (l : LinkLayout) (s : CPU) :
    wrapperObservations s (slice l 45 5) =
      (fetchGranules (s.pc) 4 ++ []) ++
      ((fetchGranules (s.pc + 4) 4 ++ []) ++
      ((fetchGranules (s.pc + 4 + 4) 4 ++ []) ++
      ((fetchGranules (s.pc + 4 + 4 + 4) 4 ++ []) ++
      ((fetchGranules (s.pc + 4 + 4 + 4 + 4) 2 ++ []) ++
      ([]))))) := by
  cases l <;> rfl

def signArgs : List (Nat × StepOp) :=
  [(0x9c,ordinary ⟨.add 10 0 9,2⟩),
   (0x9e,ordinary ⟨.addi 11 2 1888,4⟩),
   (0xa2,ordinary ⟨.addi 12 2 1824,4⟩)]

theorem sign_decode (l : LinkLayout) :
    (slice l 51 3).map projectAt = signArgs.map expectedAt := by
  cases l <;> rfl

theorem sign_args (code : CallerCode l s) (pc : s.pc = linkedAddress l + 0x9c) :
    let t := execute signArgs s
    LogicalLocalPath l (linkedAddress l) s (slice l 51 3) t ∧
      t.pc = linkedAddress l + BitVec.ofNat 64 (callSite l .sign).offset ∧
      t.mem = s.mem ∧ t.reg 2 = s.reg 2 ∧ t.reg 9 = s.reg 9 ∧ t.reg 18 = s.reg 18 ∧
      t.reg 10 = s.reg 9 ∧ t.reg 11 = s.reg 2 + 1888 ∧ t.reg 12 = s.reg 2 + 1824 := by
  have ready : Follows (linkedAddress l) signArgs s := by
    refine ⟨pc,.inl rfl, ?_,.inl rfl, ?_,.inl rfl,trivial⟩
    · change s.pc + 2 = _
      simp [pc,BitVec.add_assoc]
    · change s.pc + 2 + 4 = _
      simp [pc,BitVec.add_assoc]
  refine ⟨follow_slice code (sign_decode l) ready,?_,rfl,?_⟩
  · have next : s.pc + 2 + 4 + 4 = linkedAddress l + 0xa6 := by simp [pc,BitVec.add_assoc]
    cases l <;> exact next
  · simp (config := {decide := true}) [execute,signArgs,basic_step,
      Instruction.step,CPU.advance,CPU.put,CPU.reg]

theorem sign_events (l : LinkLayout) (s : CPU) :
    wrapperObservations s (slice l 51 3) =
      (fetchGranules (s.pc) 2 ++ []) ++
      ((fetchGranules (s.pc + 2) 4 ++ []) ++
      ((fetchGranules (s.pc + 2 + 4) 4 ++ []) ++
      ([]))) := by
  cases l <;> rfl

def signatureArgs : List (Nat × StepOp) :=
  [(0xc4,ordinary ⟨.addi 11 2 1824,4⟩),
   (0xc8,ordinary ⟨.addi 12 0 64,4⟩)]

theorem signature_decode (l : LinkLayout) :
    (slice l 63 2).map projectAt = signatureArgs.map expectedAt := by
  cases l <;> rfl

theorem signature_args (code : CallerCode l s) (pc : s.pc = linkedAddress l + 0xc4) :
    let t := execute signatureArgs s
    LogicalLocalPath l (linkedAddress l) s (slice l 63 2) t ∧
      t.pc = linkedAddress l + BitVec.ofNat 64 (callSite l .signature).offset ∧
      t.mem = s.mem ∧ t.reg 2 = s.reg 2 ∧ t.reg 9 = s.reg 9 ∧ t.reg 18 = s.reg 18 ∧
      t.reg 10 = s.reg 10 ∧ t.reg 11 = s.reg 2 + 1824 ∧ t.reg 12 = 64 := by
  have ready : Follows (linkedAddress l) signatureArgs s := by
    refine ⟨pc,.inl rfl, ?_,.inl rfl,trivial⟩
    · change s.pc + 4 = _
      simp [pc,BitVec.add_assoc]
  refine ⟨follow_slice code (signature_decode l) ready,?_,rfl,?_⟩
  · change s.pc + 4 + 4 = linkedAddress l + 0xcc
    simp [pc,BitVec.add_assoc]
  · simp (config := {decide := true}) [execute,signatureArgs,basic_step,
      Instruction.step,CPU.advance,CPU.put,CPU.reg]

theorem signature_events (l : LinkLayout) (s : CPU) :
    wrapperObservations s (slice l 63 2) =
      (fetchGranules (s.pc) 4 ++ []) ++
      ((fetchGranules (s.pc + 4) 4 ++ []) ++
      ([])) := by
  cases l <;> rfl

end Discv5.RecordBuild.RISCV64
