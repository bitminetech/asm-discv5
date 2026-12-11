import ImportedProofs.Discv5MessageDecrypt.X86_64.Prefix

namespace Discv5.MessageDecrypt.X86_64

open X86 Crypto.Baseline Crypto.X86_64
open Crypto.X86_64.Linked (CodeAuthority)

def copyPreparationOffsets : List Nat := [61, 66, 74, 83, 88, 91, 94, 99]
def openPreparationOffsets : List Nat := [107, 110, 114, 117, 124]

set_option maxRecDepth 12000 in
set_option cbv.warning false in
theorem copy_preparation_sites :
    (staticSites beforeCopy 0 102).drop 19 = copyPreparationOffsets.zip prepareCopy := by cbv

set_option maxRecDepth 12000 in
set_option cbv.warning false in
theorem open_preparation_sites :
    staticSites betweenCalls 107 127 = openPreparationOffsets.zip prepareOpen := by cbv

private theorem copy_preparation_member {wc wg : UInt32} {off : Nat} {i : Instr}
    (one : (off, i) ∈ copyPreparationOffsets.zip prepareCopy) : (off, i) ∈ linkedSites wc wg := by
  rw [← copy_preparation_sites] at one
  unfold linkedSites
  repeat apply List.mem_append_left
  exact List.mem_of_mem_drop one

private theorem open_preparation_member {wc wg : UInt32} {off : Nat} {i : Instr}
    (one : (off, i) ∈ openPreparationOffsets.zip prepareOpen) : (off, i) ∈ linkedSites wc wg := by
  rw [← open_preparation_sites] at one
  unfold linkedSites
  apply List.mem_append_left
  apply List.mem_append_left
  exact List.mem_append_right _ one

set_option maxRecDepth 14000 in
set_option maxHeartbeats 15000000 in
set_option linter.unusedSimpArgs false in
theorem copy_preparation_path {base copy gcm : Val} {wc wg : UInt32} {a : Authority} {original staged : Cpu}
    {packet header key capacity} (h : Entry base copy gcm wc wg a original packet header key capacity)
    (after : AfterGuard original staged base packet header) (enough : 17 ≤ (sealed packet.bytes header).size) :
    ∃ events, WrapperPath base wc wg a staged prepareCopy events (executeLinear prepareCopy staged) := by
  have at61 : staged.rip = base + 61#64 := by rw [after.pc, if_neg (Nat.not_lt_of_ge enough)]
  have live := after.live
  have rights := h.codeRights
  have packetPtr : staged.regs.r12 = original.regs.rdx := after.packetArg
  have stackAddress : staged.regs.get .rsp = (wrapperStack original).base + 1544#64 := by
    rw [after.stack]
    change original.regs.rsp - 1368#64 = original.regs.rsp - 2912#64 + 1544#64
    bv_omega
  have built : ∃ finish events, WrapperPath base wc wg a staged prepareCopy events finish := by
    unfold prepareCopy
    refine prepend (off := 61) ?_ ?_
    · refine wrapper_step rights (copy_preparation_member (by simp [copyPreparationOffsets, prepareCopy]))
        (by simp [at61, BitVec.add_assoc]) live (by decide) (.scalar ⟨.mov .q (.mem (adr .rsp 16)) (.reg .r15), rfl⟩) rfl ?_
      simpa [Crypto.AES128CTR.X86_64.ctrAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
        Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, putWord, adr, Ea.addr, Ea.offset,
        Size.bytes, BitVec.add_assoc, stackAddress]
        using write_data h.stackAccess 1560 8 (show 1568 ≤ 2912 by decide)
    · rw [step_putRegister _ (by exact live)]
      refine prepend (off := 66) ?_ ?_
      · refine wrapper_step rights (copy_preparation_member (by simp [copyPreparationOffsets, prepareCopy]))
          (by simp [at61, BitVec.add_assoc]) live (by decide) (.scalar ⟨.mov .q (.mem (adr .rsp 0)) (.imm 1304), rfl⟩) rfl ?_
        simpa [Crypto.AES128CTR.X86_64.ctrAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
          Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, putWord, adr, Ea.addr, Ea.offset,
          Size.bytes, BitVec.add_assoc, stackAddress]
          using write_data h.stackAccess 1544 8 (show 1552 ≤ 2912 by decide)
      · rw [step_putImmediate _ (by exact live)]
        refine prepend (off := 74) ?_ ?_
        · refine wrapper_step rights (copy_preparation_member (by simp [copyPreparationOffsets, prepareCopy]))
            (by simp [at61, BitVec.add_assoc]) live (by decide) (.scalar ⟨.mov .q (.mem (adr .rsp 8)) (.imm 24), rfl⟩) rfl ?_
          simpa [Crypto.AES128CTR.X86_64.ctrAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
            Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, putWord, adr, Ea.addr, Ea.offset,
            Size.bytes, BitVec.add_assoc, stackAddress]
            using write_data h.stackAccess 1552 8 (show 1560 ≤ 2912 by decide)
        · rw [step_putImmediate _ (by exact live)]
          refine prepend (off := 83) ?_ ?_
          · refine wrapper_step rights (copy_preparation_member (by simp [copyPreparationOffsets, prepareCopy]))
              (by simp [at61, BitVec.add_assoc]) live (by decide) (.scalar ⟨.mov .q (.reg .rsi) (.mem (adr .r12 8)), rfl⟩) rfl ?_
            simpa [Crypto.AES128CTR.X86_64.ctrAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
              Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, loadWord, adr, Ea.addr, Ea.offset,
              Size.bytes, BitVec.add_assoc, packetPtr, Regs.get, packetBuffer]
              using read_data h.packetAccess 8 8 (show 16 ≤ packet.size from
                Nat.le_trans (by decide) (Nat.le_trans h.packetLayout.1 h.packetLayout.2.2.1))
          · rw [step_loadWord _ (by exact live)]
            refine prepend (off := 88) ?_ ?_
            · refine wrapper_step rights (copy_preparation_member (by simp [copyPreparationOffsets, prepareCopy]))
                (by simp [at61, BitVec.add_assoc]) live (by decide) (.scalar ⟨.bin .add .q (.reg .rsi) (.reg .r12), rfl⟩) rfl ?_
              exact empty_data a
            · rw [step_addWord _ (by exact live)]
              refine prepend (off := 91) ?_ ?_
              · refine wrapper_step rights (copy_preparation_member (by simp [copyPreparationOffsets, prepareCopy]))
                  (by simp [at61, BitVec.add_assoc]) live (by decide) (.scalar ⟨.bin .add .q (.reg .rsi) (.reg .r14), rfl⟩) rfl ?_
                exact empty_data a
              · rw [step_addWord _ (by exact live)]
                refine prepend (off := 94) ?_ ?_
                · refine wrapper_step rights (copy_preparation_member (by simp [copyPreparationOffsets, prepareCopy]))
                    (by simp [at61, BitVec.add_assoc]) live (by decide) (.scalar ⟨.lea .q .rdi (adr .rsp 24), rfl⟩) rfl ?_
                  exact empty_data a
                · rw [step_pointer _ (by exact live)]
                  refine prepend (off := 99) ?_ ?_
                  · refine wrapper_step rights (copy_preparation_member (by simp [copyPreparationOffsets, prepareCopy]))
                      (by simp [at61, BitVec.add_assoc]) live (by decide) (.scalar ⟨.mov .q (.reg .rdx) (.reg .r15), rfl⟩) rfl ?_
                    exact empty_data a
                  · exact ⟨_, [], .nil _⟩
  obtain ⟨finish, events, path⟩ := built
  exact ⟨events, path.executes.symm ▸ path⟩

set_option maxRecDepth 14000 in
set_option maxHeartbeats 15000000 in
set_option linter.unusedSimpArgs false in
theorem open_preparation_path {base : Val} {wc wg : UInt32} {a : Authority} {staged : Cpu}
    (rights : CodeAuthority (chunks wc wg) base a) (at107 : staged.rip = base + 107#64)
    (live : staged.ms = none) :
    ∃ events, WrapperPath base wc wg a staged prepareOpen events (executeLinear prepareOpen staged) := by
  have built : ∃ finish events, WrapperPath base wc wg a staged prepareOpen events finish := by
    unfold prepareOpen
    refine prepend (off := 107) ?_ ?_
    · refine wrapper_step rights (open_preparation_member (by simp [openPreparationOffsets, prepareOpen]))
        (by simp [at107, BitVec.add_assoc]) live (by decide) (.scalar ⟨.mov .q (.reg .rdi) (.reg .rbp), rfl⟩) rfl ?_
      exact empty_data a
    · rw [step_move _ (by exact live)]
      refine prepend (off := 110) ?_ ?_
      · refine wrapper_step rights (open_preparation_member (by simp [openPreparationOffsets, prepareOpen]))
          (by simp [at107, BitVec.add_assoc]) live (by decide) (.scalar ⟨.lea .q .rsi (adr .rbx 16), rfl⟩) rfl ?_
        exact empty_data a
      · rw [step_pointer _ (by exact live)]
        refine prepend (off := 114) ?_ ?_
        · refine wrapper_step rights (open_preparation_member (by simp [openPreparationOffsets, prepareOpen]))
            (by simp [at107, BitVec.add_assoc]) live (by decide) (.scalar ⟨.mov .q (.reg .rdx) (.reg .rsp), rfl⟩) rfl ?_
          exact empty_data a
        · rw [step_move _ (by exact live)]
          refine prepend (off := 117) ?_ ?_
          · refine wrapper_step rights (open_preparation_member (by simp [openPreparationOffsets, prepareOpen]))
              (by simp [at107, BitVec.add_assoc]) live (by decide) (.scalar ⟨.lea .q .rcx (adr .rbx 528), rfl⟩) rfl ?_
            exact empty_data a
          · rw [step_pointer _ (by exact live)]
            refine prepend (off := 124) ?_ ?_
            · refine wrapper_step rights (open_preparation_member (by simp [openPreparationOffsets, prepareOpen]))
                (by simp [at107, BitVec.add_assoc]) live (by decide) (.scalar ⟨.mov .q (.reg .r8) (.reg .r13), rfl⟩) rfl ?_
              exact empty_data a
            · exact ⟨_, [], .nil _⟩
  obtain ⟨finish, events, path⟩ := built
  exact ⟨events, path.executes.symm ▸ path⟩

end Discv5.MessageDecrypt.X86_64
