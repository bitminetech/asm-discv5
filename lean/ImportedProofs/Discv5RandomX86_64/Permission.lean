import ImportedProofs.Discv5RandomX86_64.Call

namespace Discv5.Random.X86_64
open X86 Crypto.X86_64 Crypto.Baseline
open Discv5.Reseed.X86_64
  (privateStack locals childStack geometry own_base_nat return_base child_stack_nat local_base_nat valid_within)
open Crypto.ARM64.Imported (caller_region_contains_offset)

attribute [local irreducible] Mem.readSize Mem.writeSize


theorem PermissionEntry_at {base sha d authority orig s}
    (entry : Entry base sha d orig authority) (live : s.ms = none)
    (sp : stack s = locals orig) (state : s.regs.get .rbx = orig.regs.get .rdi)
    (loaded : ImageLoaded sha s.mem) :
    PermissionEntry sha (childEntry base sha s) (message s) 64 authority := by
  let c := childEntry base sha s
  have geo := geometry orig entry.stackBelow
  have below := entry.stackBelow
  have outside := source_outside entry sp state
  obtain ⟨running,pc,stackReg,input,output⟩ := child_regs base sha s live
  have csp : c.regs.get .rsp = childStack orig := by
    simpa only [c, sp, childStack] using stackReg
  have frameBaseEq : frameBase c = (privateStack orig).base := by
    unfold frameBase privateStack
    rw [csp,return_base,BitVec.sub_sub]
    rfl
  have inputEq : inputRegion c 64 = ⟨locals orig,64⟩ := by simp [inputRegion,c,input,sp]
  have resultEq : outputRegion c = ⟨locals orig + 64#64,32⟩ := by simp [outputRegion,c,output,sp]
  have stackEq : stackRegion c = ⟨(privateStack orig).base,512⟩ := by
    simp [stackRegion,frameBaseEq]
  have localNat := local_base_nat orig entry.stackBelow
  have resultNat : (locals orig + 64#64).toNat = (locals orig).toNat + 64 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt]
    · rfl
    · have g := geo.localValid
      change (locals orig).toNat + 152 ≤ 2^64 at g
      change (locals orig).toNat + 64 < 2^64
      omega
  have localBounds (reg : Region) (low : (locals orig).toNat ≤ reg.base.toNat)
      (hi : reg.base.toNat + reg.bytes ≤ (locals orig).toNat + 152) :
      reg.Valid ∧ Discv5.Reseed.X86_64.Within (privateStack orig) reg := by
    obtain ⟨ok, whereAt⟩ := valid_within ⟨locals orig,152⟩ reg geo.localValid low hi
    exact ⟨ok, ⟨fun p there => geo.localInside.contained _ (whereAt.contained _ there)⟩⟩
  have inputBounds := localBounds (inputRegion c 64) (by rw [inputEq])
    (by rw [inputEq]; change (locals orig).toNat + 64 ≤ (locals orig).toNat + 152; omega)
  have outputBounds := localBounds (outputRegion c) (by rw [resultEq]; change _ ≤ (locals orig + 64#64).toNat; omega)
    (by rw [resultEq]; change (locals orig + 64#64).toNat + 32 ≤ _ + 152; omega)
  have stackBelow : (privateStack orig).base.toNat + 512 = (locals orig).toNat := by
    have own := own_base_nat orig entry.stackBelow
    omega
  have returnWithin : ∀ p, (Region.mk (c.regs.get .rsp) 8).Contains p →
      (privateStack orig).Contains p := by
    intro p hp
    apply geo.returnInside.contained
    rwa [csp] at hp
  have calleeFrame : ∀ p, (Region.mk (frameBase c) 504).Contains p →
      (privateStack orig).Contains p := by
    intro p hp
    rw [frameBaseEq] at hp
    unfold Region.Contains at hp ⊢
    dsimp only at hp ⊢
    change _ ∧ p.toNat < (privateStack orig).base.toNat + 664
    omega
  have privateByte : ∀ p, (callBorrow sha c 64).protected p →
      (imageRegion sha).Contains p ∨ (privateStack orig).Contains p := by
    rintro p ((pInput | pCode | pRet) | (pOutput | pStack))
    · exact Or.inr (inputBounds.2.contained _ pInput)
    · exact Or.inl pCode
    · exact Or.inr (returnWithin _ pRet)
    · exact Or.inr (outputBounds.2.contained _ pOutput)
    · exact Or.inr (calleeFrame _ pStack)
  obtain ⟨size,off,count⟩ := call_words base sha s live outside
  refine
    { live := running, pc := pc, loaded := ?_, layout := message_layout s,
      size64 := by change 64 < 2^64; decide, accessible := Nat.le_refl 64, bound := by rw [message_size]; decide,
      stackAligned := ?_, inputAligned := ?_, inputValid := inputBounds.1,
      outputValid := outputBounds.1, stackValid := stackEq ▸ geo.callStackValid,
      imageValid := entry.shaValid, inputStack := ?_, imageStack := ?_,
      stackOutput := ?_, imageOutput := ?_, inputOutput := ?_,
      imageCanonical := ?_, returnCanonical := ?_,
      sizeWord := size, offsetWord := off, countWord := count, bytes := call_byte base sha s live outside,
      canonicalData := ?_, readable := ?_, writable := ?_, executable := ?_ }
  · intro i hi
    have inCode := caller_region_contains_offset _ entry.shaValid i hi
    have shared : (scope base sha orig).shared (sha + BitVec.ofNat 64 i) := Or.inr (Or.inl inCode)
    rw [child_frame entry live sp state _
      (fun h => entry.separate _ (Or.inl h) shared)
      (fun h => entry.separate _ (Or.inr (Or.inl h)) shared)]
    exact loaded i hi
  · rw [csp, child_stack_nat orig entry.stackBelow]
    have alignment := entry.stackAligned
    omega
  · rw [input,sp,localNat]
    have alignment := entry.stackAligned
    omega
  · rw [inputEq,stackEq]
    intro p ⟨a,b⟩
    unfold Region.Contains at a b
    dsimp only at a b
    omega
  · rw [stackEq]
    exact fun p ⟨a,b⟩ => entry.separate p (Or.inl (geo.callStackInside.contained p b)) (Or.inr (Or.inl a))
  · rw [resultEq,stackEq]
    intro p ⟨a,b⟩
    unfold Region.Contains at a b
    dsimp only at a b
    omega
  · exact fun p ⟨a,b⟩ => entry.separate p (Or.inl (outputBounds.2.contained p b)) (Or.inr (Or.inl a))
  · rw [inputEq,resultEq]
    intro p ⟨a,b⟩
    unfold Region.Contains at a b
    dsimp only at a b
    omega
  · exact fun p h => entry.baseCanonical p (Or.inl (Or.inr (Or.inl h)))
  · rw [stackReg,child_return]
    exact entry.baseCanonical _ (Or.inl (Or.inl
      (caller_region_contains_offset _ entry.programValid continuation (by change 135 < 183; decide))))
  · intro p hp
    rcases privateByte p hp with inSha | inStack
    · exact entry.baseCanonical p (Or.inl (Or.inr (Or.inl inSha)))
    · exact entry.baseCanonical p (Or.inr (Or.inl inStack))
  · intro p hp
    rcases privateByte p (callRead_protected hp) with inSha | inStack
    · exact entry.readable p (Or.inl (Or.inr (Or.inl inSha)))
    · exact entry.readable p (Or.inr (Or.inl inStack))
  · rintro p (out | inside)
    · exact entry.writable p (Or.inl (outputBounds.2.contained p out))
    · exact entry.writable p (Or.inl (calleeFrame p inside))
  · intro i hi
    exact entry.executable _ (Or.inr (caller_region_contains_offset _ entry.shaValid i
      (Nat.lt_of_lt_of_le hi (by decide +kernel : codeEnd ≤ Crypto.X86_64.image.size))))

end Discv5.Random.X86_64
