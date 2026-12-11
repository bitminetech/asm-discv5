import ImportedProofs.Discv5HashX86_64.Frame

namespace Discv5.Hash.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X86_64 (callBorrow callRead_protected frameBase inputRegion outputRegion stackRegion codeEnd)
open Crypto.Keccak256.X86_64 (callMemory)

set_option maxRecDepth 32768
set_option maxHeartbeats 1500000

structure ChildRegisters (original child : Cpu) : Prop where
  stack : child.regs.get .rsp = localBase original - 8#64
  input : child.regs.get .rdi = localBase original
  output : child.regs.get .rsi = original.regs.get .rdx

theorem sha_registers {s dispatch : Cpu} (base sha : Val)
    (stack : dispatch.regs.get .rsp = localBase s)
    (input : dispatch.regs.get .rdi = localBase s)
    (output : dispatch.regs.get .rsi = s.regs.get .rdx) :
    ChildRegisters s (shaEntry base sha dispatch) := by
  constructor <;> simp [shaEntry, stack, input, output, Regs.get_set_ne]

theorem keccak_registers {s dispatch : Cpu} (base keccak : Val)
    (stack : dispatch.regs.get .rsp = localBase s)
    (input : dispatch.regs.get .rdi = localBase s)
    (output : dispatch.regs.get .rsi = s.regs.get .rdx) :
    ChildRegisters s (keccakEntry base keccak dispatch) := by
  constructor
  · simp [keccakEntry, stack]
  · simp [keccakEntry, input, Regs.get_set_ne]
  · simp [keccakEntry, output, Regs.get_set_ne]

theorem sha_geometry {base sha keccak : Val} {s child : Cpu} {n : Nat}
    (regions : WrapperRegions base sha keccak s n) (regs : ChildRegisters s child) :
    let borrowed := callBorrow sha child 328
    (∀ p, borrowed.protected p → (scope s n base sha keccak).protected p) ∧
    (∀ p, borrowed.exclusive p → (scope s n base sha keccak).exclusive p) := by
  have ⟨_, frame, _⟩ := childFrame s regions.stackBelow (Nat.le_refl 504)
  have below {p : Val} (inside : (⟨frameBase child, 504⟩ : Region).Contains p) :
      (writableStack s).Contains p := by
    apply frame p
    rw [frameBase, regs.stack] at inside
    exact ⟨inside.1, Nat.lt_of_lt_of_le inside.2 (Nat.le_add_right _ 8)⟩
  have link {p : Val} (inside : (⟨child.regs.get .rsp, 8⟩ : Region).Contains p) :
      (writableStack s).Contains p := by
    apply frame p
    rw [regs.stack] at inside
    have lower := child_stack_nat s regions.stackBelow
    have capacity := regions.stackBelow
    have frameStart : (localBase s - 8#64 - 504#64).toNat = (localBase s - 8#64).toNat - 504 := by
      apply BitVec.toNat_sub_of_le
      change 504 ≤ (localBase s - 8#64).toNat
      omega
    change (localBase s - 8#64 - 504#64).toNat ≤ p.toNat ∧
      p.toNat < (localBase s - 8#64 - 504#64).toNat + (504+8)
    change (localBase s - 8#64).toNat ≤ p.toNat ∧ p.toNat < (localBase s - 8#64).toNat + 8 at inside
    rw [frameStart]
    omega
  have output {p : Val} : (outputRegion child).Contains p → (digestOutput s).Contains p := by
    intro hit
    simpa only [outputRegion, digestOutput, regs.output] using hit
  have input {p : Val} : (inputRegion child 328).Contains p → (packedInput s).Contains p := by
    intro hit
    simpa only [inputRegion, packedInput, regs.input] using hit
  constructor
  · rintro p ((arr | img | ret) | (digest | stack))
    · exact .inr (.inl (packed_inside regions.stackBelow (input arr)))
    · exact .inl (.inr (.inr (.inr (.inl img))))
    · exact .inr (.inl (link ret))
    · exact .inr (.inr (output digest))
    · exact .inr (.inl (below stack))
  · rintro p (digest | stack)
    · exact .inr (output digest)
    · exact .inl (below stack)

theorem sha_placement {base sha keccak : Val} {s child : Cpu} {n : Nat}
    {authority : Authority} {message : Crypto.Reference.ByteList}
    (regions : WrapperRegions base sha keccak s n) (regs : ChildRegisters s child)
    (readable : ∀ p, (scope s n base sha keccak).protected p → authority.readable p)
    (writable : ∀ p, (scope s n base sha keccak).exclusive p → authority.writable p)
    (executable : ∀ p, (shaBytes sha).Contains p → authority.executable p) :
    SHAPlacement sha child message 328 authority := by
  have ⟨covers, writes⟩ := sha_geometry regions regs
  have ⟨valid, inside, separate⟩ := childFrame s regions.stackBelow (Nat.le_refl 504)
  have stack : stackRegion child = ⟨localBase s - 8#64 - 504#64, 512⟩ := by
    simp only [stackRegion, frameBase, regs.stack]
    rfl
  have input : inputRegion child 328 = packedInput s := by
    simp only [inputRegion, packedInput, regs.input]
  have output : outputRegion child = digestOutput s := by
    simp only [outputRegion, digestOutput, regs.output]
  refine ⟨?_, ?_, ?_, ?_, ?_, regions.shaValid, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [regs.stack]
    exact child_stack_aligned s regions.stackBelow regions.stackAlign
  · rw [regs.input]
    exact packed_aligned s regions.stackBelow regions.stackAlign
  · rw [input]
    exact packed_valid s regions.stackBelow
  · rw [output]
    exact regions.digestValid
  · rw [stack]
    exact valid
  · rw [input, stack]
    exact fun p h => separate p ⟨h.2, h.1⟩
  · rw [stack]
    exact fun p h => regions.separate p (.inl (inside p h.2)) (.inr (.inr (.inr (.inl h.1))))
  · rw [stack, output]
    exact fun p h => regions.stackDigest p ⟨inside p h.1, h.2⟩
  · rw [output]
    exact fun p h => regions.separate p (.inr h.2) (.inr (.inr (.inr (.inl h.1))))
  · rw [input, output]
    exact fun p h => regions.stackDigest p ⟨packed_inside regions.stackBelow h.1, h.2⟩
  · exact fun p h => regions.canonicalData p (.inl (.inr (.inr (.inr (.inl h)))))
  · exact fun p h => regions.canonicalData p (covers p h)
  · exact fun p h => readable p (covers p (callRead_protected h))
  · exact fun p h => writable p (writes p h)
  · intro i limit
    exact executable _ (caller_region_contains_offset _ regions.shaValid i
      (Nat.lt_of_lt_of_le limit (by decide +kernel : codeEnd ≤ Crypto.X86_64.image.size)))

theorem keccak_geometry {base sha keccak : Val} {s child : Cpu} {n : Nat}
    (regions : WrapperRegions base sha keccak s n) (regs : ChildRegisters s child) :
    let memory := callMemory keccak child 328
    memory.input = packedInput s ∧ memory.digest = digestOutput s ∧ memory.image = keccakBytes keccak ∧
    memory.frame = ⟨localBase s - 8#64 - 488#64, 496⟩ ∧
    (∀ p, memory.scope.protected p → (scope s n base sha keccak).protected p) ∧
    (∀ p, memory.scope.exclusive p → (scope s n base sha keccak).exclusive p) := by
  have ip : (callMemory keccak child 328).input = packedInput s := by
    simp only [callMemory, packedInput, regs.input]
  have out : (callMemory keccak child 328).digest = digestOutput s := by
    simp only [callMemory, digestOutput, regs.output]
  have img : (callMemory keccak child 328).image = keccakBytes keccak := rfl
  have st : (callMemory keccak child 328).frame = ⟨localBase s - 8#64 - 488#64, 496⟩ := by
    simp only [callMemory, Crypto.Keccak256.X86_64.frameBase, regs.stack]
  have ⟨_, inside, _⟩ := childFrame s regions.stackBelow (by decide : 488 ≤ 504)
  refine ⟨ip, out, img, st, ?_, ?_⟩
  · rintro p ((input | image) | (digest | stack))
    · rw [ip] at input
      exact .inr (.inl (packed_inside regions.stackBelow input))
    · exact .inl (.inr (.inr (.inr (.inr image))))
    · rw [out] at digest
      exact .inr (.inr digest)
    · rw [st] at stack
      exact .inr (.inl (inside p stack))
  · rintro p (digest | stack)
    · rw [out] at digest
      exact .inr digest
    · rw [st] at stack
      exact .inl (inside p stack)

theorem keccak_placement {base sha keccak : Val} {s child : Cpu} {n : Nat}
    (regions : WrapperRegions base sha keccak s n) (regs : ChildRegisters s child)
    (bounded : n ≤ 304) :
    KeccakPlacement keccak child (messageAt s n) 328 := by
  have ⟨input, output, image, stack, covers, _⟩ := keccak_geometry regions regs
  have ⟨valid, inside, separate⟩ := childFrame s regions.stackBelow (by decide : 488 ≤ 504)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, message_layout s n bounded, Nat.le_refl 328, by change 328 < 2^64; decide⟩
  · rw [input]
    exact packed_valid s regions.stackBelow
  · rw [stack]
    exact valid
  · rw [output]
    exact regions.digestValid
  · rw [image]
    exact regions.keccakValid
  · rw [input, stack]
    exact fun p h => separate p ⟨h.2, h.1⟩
  · rw [output, stack]
    exact fun p h => regions.stackDigest p ⟨inside p h.2, h.1⟩
  · rw [output, image]
    exact fun p h => regions.separate p (.inr h.1) (.inr (.inr (.inr (.inr h.2))))
  · rw [stack, image]
    exact fun p h => regions.separate p (.inl (inside p h.1)) (.inr (.inr (.inr (.inr h.2))))
  · rw [output, input]
    exact fun p h => regions.stackDigest p ⟨packed_inside regions.stackBelow h.2, h.1⟩
  · rw [regs.input]
    exact packed_aligned s regions.stackBelow regions.stackAlign
  · rw [regs.stack]
    exact child_stack_aligned s regions.stackBelow regions.stackAlign
  · rw [regs.stack, child_stack_nat s regions.stackBelow]
    have := regions.stackBelow
    omega
  · exact fun p h => regions.canonicalData p (covers p h)

end Discv5.Hash.X86_64
