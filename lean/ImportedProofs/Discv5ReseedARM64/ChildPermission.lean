import ImportedProofs.Discv5ReseedARM64.ChildEntry

namespace Discv5.Reseed.ARM64
open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Discv5.ARM64.SHA256 (modelAuthority)

set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

theorem child_stack_base (s : State) : privateSP s - 416#64 = s.sp - 608#64 := by
  simp [privateSP, localStackBytes, BitVec.sub_eq_add_neg, BitVec.add_assoc]

abbrev childStack (s : State) : Region := ⟨s.sp - 608#64, 416⟩

theorem child_frame {base target : Word} {branch : BitVec 32} {s : State}
    (entry : Entry base target branch s) (addr : Word)
    (outside : ¬ (scratchRegion s).Contains addr) :
    (childState s target).mem.cells addr = (beforeBody s).mem.cells addr := by
  rw [child_mem entry]
  exact writeWords_outside _ _ _ _ _ (caller_outside_delta (scratchRegion s)
    (frame_valid entry (by decide) (by decide)) addr outside)

theorem child_frame_full {base target : Word} {branch : BitVec 32} {s : State}
    (entry : Entry base target branch s) (addr : Word)
    (outside : ¬ (stackRegion s).Contains addr) :
    (childState s target).mem.cells addr = s.mem.cells addr := by
  rw [child_frame entry addr (fun h => outside (local_stack_in entry 192 88 (by decide) (by decide) _ h)),
    before_body_frame entry addr outside]

theorem codeLoaded_through_cells {prog : Program} {before after : Arm64.Memory}
    (loaded : prog.CodeLoaded before)
    (unchanged : ∀ i, i < prog.code.length →
      after.cells (prog.base + BitVec.ofNat 64 i) = before.cells (prog.base + BitVec.ofNat 64 i)) :
    prog.CodeLoaded after := by
  obtain ⟨alignment, fit, cells⟩ := codeLoaded_iff.mp loaded
  refine codeLoaded_iff.mpr ⟨alignment, fit, fun i hi => ?_⟩
  simpa only [Arm64.Memory.read8, Arm64.Memory.perm, Arm64.Memory.isLazyFree,
    unchanged i hi] using cells i hi

theorem child_loaded {base target : Word} {branch : BitVec 32} {s : State}
    (entry : Entry base target branch s) : (program target).CodeLoaded (childState s target).mem := by
  apply codeLoaded_through_cells entry.child
  intro i hi
  change i < 896 at hi
  apply child_frame_full entry
  intro inside
  exact entry.stackChild _ ⟨inside, caller_region_contains_offset _ entry.childCodeValid i hi⟩

theorem childStack_scratch {base target : Word} {branch : BitVec 32} {s : State}
    (entry : Entry base target branch s) : (childStack s).Disjoint (scratchRegion s) := by
  intro p h
  have reserve := entry.stackReserve
  rcases h with ⟨h₁, h₂⟩
  change (s.sp - 608#64).toNat ≤ p.toNat ∧ p.toNat < (s.sp - 608#64).toNat + 416 at h₁
  change (s.sp - 192#64).toNat ≤ p.toNat ∧ p.toNat < (s.sp - 192#64).toNat + 88 at h₂
  rw [stack_address s 608 reserve] at h₁
  rw [stack_address s 192 (by omega)] at h₂
  omega

theorem child_read_grant {base target : Word} {branch : BitVec 32} {s : State}
    (entry : Entry base target branch s) (p : Word) (grant : s.mem.canRead p 1 = true) :
    (childState s target).mem.canRead p 1 = true := by
  rw [child_mem entry, beforeBody_mem]
  apply writeWords_canRead
  unfold frameMem
  exact writeWords_canRead _ _ _ _ _ _ grant

theorem child_write_grant {base target : Word} {branch : BitVec 32} {s : State}
    (entry : Entry base target branch s) (p : Word) (grant : s.mem.canWrite p 1 = true) :
    (childState s target).mem.canWrite p 1 = true := by
  rw [child_mem entry, beforeBody_mem]
  unfold frameMem
  simpa only [writeWords_canWrite] using grant

theorem child_header {base target : Word} {branch : BitVec 32} {s : State}
    (entry : Entry base target branch s) (i : Fin 3) :
    (childState s target).mem.read64 (privateSP s + BitVec.ofNat 64 (8 * i.val)) =
      ([88#64, 24#64, 64#64][i.val]'i.isLt) := by
  rw [child_mem entry, writeWords_word _ _ _ _ _ (by have := i.isLt; omega) (by decide)]
  rcases i with ⟨i, bound⟩
  interval_cases i <;> rfl

attribute [local irreducible] childState

private theorem permissions_of_child_facts {base target : Word} {branch : BitVec 32} {s : State}
    (entry : Entry base target branch s)
    (t : State)
    (sp : t.sp = privateSP s) (x0 : t.readReg64 .x0 = privateSP s) (x1 : t.readReg64 .x1 = keyAddress s)
    (pc : t.pc = target) (running : t.status = .Running)
    (loaded : (program target).CodeLoaded t.mem)
    (readGrant : ∀ p, s.mem.canRead p 1 = true → t.mem.canRead p 1 = true)
    (writeGrant : ∀ p, s.mem.canWrite p 1 = true → t.mem.canWrite p 1 = true)
    (sizeHeader : t.mem.read64 (privateSP s) = 88#64)
    (offsetHeader : t.mem.read64 (privateSP s + 8#64) = 24#64)
    (countHeader : t.mem.read64 (privateSP s + 16#64) = 64#64)
    (messageBytes : ∀ i : Fin (message s).bytes.size,
      t.mem.read8 (privateSP s + BitVec.ofNat 64 ((message s).offset + i.val)) =
        ((message s).bytes.get! i.val).toBitVec) :
    PermissionViewInputs target t (message s) 88 (modelAuthority t.mem) := by
  have stackAddr : (privateSP s).toNat = s.sp.toNat - 192 := stack_address s 192 (by have := entry.stackReserve; omega)
  have reserve := entry.stackReserve
  have spAlign := entry.spAligned
  have stateValid := entry.stateValid
  have stateAlign := entry.stateAligned
  change (s.readReg64 .x0).toNat + 0x3be90 ≤ 2 ^ 64 at stateValid
  have childInput : callerInput t 88 = scratchRegion s := by simp only [callerInput, x0, scratchRegion]
  have childOutput : callerOutput t = keyRegion s := by simp only [callerOutput, x1, keyRegion]
  have childFrame : callerStack t = childStack s := by simp only [callerStack, entryStack, sp, child_stack_base]
  have frameSub : ∀ p, (childStack s).Contains p → (stackRegion s).Contains p :=
    fun p h => local_stack_in entry 608 416 (by decide) (by decide) p h
  have inputSub : ∀ p, (scratchRegion s).Contains p → (stackRegion s).Contains p :=
    fun p h => local_stack_in entry 192 88 (by decide) (by decide) p h
  have inputRead : ∀ p, (scratchRegion s).Contains p → t.mem.canRead p 1 = true :=
    fun p h => readGrant p (entry.stackRead p (inputSub p h))
  obtain ⟨codeAlign, _, codeCells⟩ := codeLoaded_iff.mp loaded
  change target.toNat % 4 = 0 at codeAlign
  have codePerm : ∀ p, (callerImage target).Contains p → t.mem.perm p = some Perm.rx ∧ t.mem.isLazyFree p = false := by
    intro p hp
    let i := (p - target).toNat
    have fit : i < (program target).code.length := by
      change i < 896
      change target.toNat ≤ p.toNat ∧ p.toNat < target.toNat + 896 at hp
      change (p - target).toNat < 896
      rw [BitVec.toNat_sub_of_le hp.1]
      omega
    have address : target + BitVec.ofNat 64 i = p := address_reconstruct _ _
    simpa only [show (program target).base = target from rfl, address] using (codeCells i fit).2
  have messageCount : (message s).bytes.size = 64 := byteList_count _ _
  refine
    { layout := byteList_layout _ _
      size64 := by change 88 < 2 ^ 64; decide
      accessible := by change 88 ≤ 88; decide
      headerFits := by decide
      length := by rw [show (message s).bytes.size = 64 from byteList_count _ _]; decide
      messageAligned := by rw [x0, stackAddr]; omega
      digestAligned := ?_
      stackAligned := by rw [sp, stackAddr]; omega
      stackAvailable := by rw [sp, stackAddr]; omega
      inputValid := by rw [childInput]; exact frame_valid entry (by decide) (by decide)
      outputValid := by rw [childOutput]; exact key_region_valid entry
      stackValid := by rw [childFrame]; exact frame_valid entry (by decide) (by decide)
      imageValid := entry.childCodeValid
      outputInput := by
        rw [childOutput, childInput]
        exact fun p h => entry.stackState _ ⟨inputSub p h.2, key_inside_state entry p h.1⟩
      outputStack := by
        rw [childOutput, childFrame]
        exact fun p h => entry.stackState _ ⟨frameSub p h.2, key_inside_state entry p h.1⟩
      outputImage := by
        rw [childOutput]
        exact fun p h => entry.stateChild _ ⟨key_inside_state entry p h.1, h.2⟩
      stackInput := by rw [childFrame, childInput]; exact childStack_scratch entry
      stackImage := by rw [childFrame]; exact fun p h => entry.stackChild _ ⟨frameSub p h.1, h.2⟩
      inputAccessible := by rw [childInput]; exact inputRead
      headerRead := ?_
      payloadRead := ?_
      stackRead := by rw [childFrame]; exact fun p h => readGrant p (entry.stackRead p (frameSub p h))
      stackWrite := by rw [childFrame]; exact fun p h => writeGrant p (entry.stackWrite p (frameSub p h))
      outputWrite := by rw [childOutput]; exact fun p h => writeGrant p (entry.keyWrite p h)
      imageRead := ?_
      imageExec := ?_
      sizeValue := (congrArg t.mem.read64 x0).trans sizeHeader
      offsetValue := (congrArg (fun address => t.mem.read64 (address + 8#64)) x0).trans offsetHeader
      countValue := (congrArg (fun address => t.mem.read64 (address + 16#64)) x0).trans
        (countHeader.trans (congrArg (BitVec.ofNat 64) messageCount.symm))
      bytes := fun i => (congrArg
        (fun address => t.mem.read8 (address + BitVec.ofNat 64 ((message s).offset + i.val))) x0).trans
        (messageBytes i)
      pc := pc
      running := running
      codeAligned := codeAlign
      codeBytes := fun i hi => (codeCells i hi).1 }
  · rw [x1]
    have keyNat : (keyAddress s).toNat = (s.readReg64 .x0).toNat + 112 := by
      unfold keyAddress keyOffset
      rw [BitVec.toNat_add]
      exact Nat.mod_eq_of_lt (by
        have cap : (s.readReg64 .x0).toNat + 245392 ≤ 18446744073709551616 := stateValid
        change (s.readReg64 .x0).toNat + 112 < 18446744073709551616
        omega)
    rw [keyNat]
    omega
  · intro p hp
    apply inputRead
    change (t.readReg64 .x0).toNat ≤ p.toNat ∧ p.toNat < (t.readReg64 .x0).toNat + 24 at hp
    rw [x0] at hp
    change (privateSP s).toNat ≤ p.toNat ∧ p.toNat < (privateSP s).toNat + 88
    omega
  · intro p hp
    apply inputRead
    have payloadBase : (t.readReg64 .x0 + 24#64).toNat = (privateSP s).toNat + 24 := by
      rw [x0, BitVec.toNat_add]
      exact Nat.mod_eq_of_lt (by
        have cap : s.sp.toNat < 18446744073709551616 := s.sp.isLt
        change (privateSP s).toNat + 24 < 18446744073709551616
        omega)
    have payloadLength : (message s).bytes.size = 64 := messageCount
    have offset : BitVec.ofNat 64 (message s).offset = 24#64 := rfl
    simp only [callerPayload, Region.Contains, offset, payloadBase, payloadLength] at hp
    change (privateSP s).toNat ≤ p.toNat ∧ p.toNat < (privateSP s).toNat + 88
    omega
  · intro p hp
    obtain ⟨perm, noLazy⟩ := codePerm p hp
    simp [modelAuthority, Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree, perm, noLazy, Perm.rx]
  · intro p hp
    obtain ⟨perm, _⟩ := codePerm p hp
    simp [modelAuthority, Arm64.Memory.canExec, Arm64.Memory.allPerm, perm, Perm.rx]

theorem child_permissions {base target : Word} {branch : BitVec 32} {s : State}
    (entry : Entry base target branch s) :
    PermissionViewInputs target (childState s target) (message s) 88
      (modelAuthority (childState s target).mem) := by
  obtain ⟨sp, x0, x1, _, pc, running⟩ := child_registers entry
  have messageCount : (message s).bytes.size = 64 := byteList_count _ _
  let t := childState s target
  have sizeHeader := child_header entry ⟨0, by decide⟩
  change t.mem.read64 (privateSP s + 0#64) = 88#64 at sizeHeader
  rw [BitVec.add_zero] at sizeHeader
  have offsetHeader := child_header entry ⟨1, by decide⟩
  change t.mem.read64 (privateSP s + 8#64) = 24#64 at offsetHeader
  have countHeader := child_header entry ⟨2, by decide⟩
  change t.mem.read64 (privateSP s + 16#64) = 64#64 at countHeader
  exact permissions_of_child_facts entry t sp x0 x1 pc running (child_loaded entry)
    (child_read_grant entry) (child_write_grant entry)
    sizeHeader offsetHeader countHeader
    (fun i => child_has_payload entry ⟨i.val, messageCount ▸ i.isLt⟩)

end Discv5.Reseed.ARM64
