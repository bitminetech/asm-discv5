import ImportedProofs.Discv5MessageDecrypt.X86_64.LocalGrants

namespace Discv5.MessageDecrypt.X86_64

open X86 Crypto.Baseline

def prologueOffsets : List Nat := [0, 1, 2, 4, 6, 8, 10, 17, 20, 23, 26, 29, 36]

set_option maxRecDepth 12000 in
set_option cbv.warning false in
theorem prologue_sites : (staticSites beforeCopy 0 102).take 13 = prologueOffsets.zip prologue := by
  cbv

private theorem prologue_mem {copy gcm : UInt32} {off : Nat} {i : Instr}
    (member : (off, i) ∈ prologueOffsets.zip prologue) : (off, i) ∈ linkedSites copy gcm := by
  rw [← prologue_sites] at member
  have first := List.mem_of_mem_take member
  unfold linkedSites
  repeat apply List.mem_append_left
  exact first

private theorem stack_push_grant {authority : Authority} {original current : Cpu}
    (stack : Crypto.AES128GCMAE.X86_64.WriteRegion authority (wrapperStack original))
    (sp : current.regs.rsp = original.regs.rsp - BitVec.ofNat 64 (2912 - (offset + 8)))
    (inside : offset + 8 ≤ 2912) :
    DataGrants authority [⟨true, current.regs.rsp - 8#64, 8⟩] := by
  have address : current.regs.rsp - 8#64 =
      (wrapperStack original).base + BitVec.ofNat 64 offset := by
    rw [sp]
    change original.regs.rsp - BitVec.ofNat 64 (2912 - (offset + 8)) - 8#64 =
      original.regs.rsp - 2912#64 + BitVec.ofNat 64 offset
    have diff : (2912 - (offset + 8)) + offset + 8 = 2912 := by omega
    have bits := congrArg (BitVec.ofNat 64) diff
    simp only [BitVec.ofNat_add] at bits
    bv_omega
  rw [address]
  exact write_data stack offset 8 inside

theorem prepend {base : Val} {wc wg : UInt32} {a : Authority} {s : Cpu}
    {off : Nat} {i : Instr} {rest : List Instr}
    (front : WrapperStep base wc wg a s off i ((Crypto.AES128CTR.X86_64.ctrAccesses s i).getD []))
    (tail : ∃ out events, WrapperPath base wc wg a (step i s) rest events out) :
    ∃ out events, WrapperPath base wc wg a s (i :: rest) events out := by
  obtain ⟨out, events, path⟩ := tail
  exact ⟨out, _, .cons front path⟩

set_option maxRecDepth 14000 in
set_option maxHeartbeats 15000000 in
set_option linter.unusedSimpArgs false in
private theorem some_prologue_path {base copy gcm : Val} {wc wg : UInt32} {a : Authority} {s : Cpu}
    {packet header key capacity} (h : Entry base copy gcm wc wg a s packet header key capacity) :
    ∃ out events, WrapperPath base wc wg a s prologue events out := by
  unfold prologue
  refine prepend (off := 0) ?_ ?_
  · refine wrapper_step h.codeRights (prologue_mem (by simp [prologueOffsets, prologue]))
      (by simp [h.pc, BitVec.add_assoc]) h.live (by decide) (.scalar ⟨.push .rbx, rfl⟩) rfl ?_
    apply stack_push_grant (offset := 2904) h.stackAccess _ (by decide)
    simp [Regs.get, Regs.set, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  · rw [step_save _ (by exact h.live)]
    refine prepend (off := 1) ?_ ?_
    · refine wrapper_step h.codeRights (prologue_mem (by simp [prologueOffsets, prologue]))
        (by simp [h.pc, BitVec.add_assoc]) h.live (by decide) (.scalar ⟨.push .rbp, rfl⟩) rfl ?_
      apply stack_push_grant (offset := 2896) h.stackAccess _ (by decide)
      simp [Regs.get, Regs.set, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    · rw [step_save _ (by exact h.live)]
      refine prepend (off := 2) ?_ ?_
      · refine wrapper_step h.codeRights (prologue_mem (by simp [prologueOffsets, prologue]))
          (by simp [h.pc, BitVec.add_assoc]) h.live (by decide) (.scalar ⟨.push .r12, rfl⟩) rfl ?_
        apply stack_push_grant (offset := 2888) h.stackAccess _ (by decide)
        simp [Regs.get, Regs.set, BitVec.sub_eq_add_neg, BitVec.add_assoc]
      · rw [step_save _ (by exact h.live)]
        refine prepend (off := 4) ?_ ?_
        · refine wrapper_step h.codeRights (prologue_mem (by simp [prologueOffsets, prologue]))
            (by simp [h.pc, BitVec.add_assoc]) h.live (by decide) (.scalar ⟨.push .r13, rfl⟩) rfl ?_
          apply stack_push_grant (offset := 2880) h.stackAccess _ (by decide)
          simp [Regs.get, Regs.set, BitVec.sub_eq_add_neg, BitVec.add_assoc]
        · rw [step_save _ (by exact h.live)]
          refine prepend (off := 6) ?_ ?_
          · refine wrapper_step h.codeRights (prologue_mem (by simp [prologueOffsets, prologue]))
              (by simp [h.pc, BitVec.add_assoc]) h.live (by decide) (.scalar ⟨.push .r14, rfl⟩) rfl ?_
            apply stack_push_grant (offset := 2872) h.stackAccess _ (by decide)
            simp [Regs.get, Regs.set, BitVec.sub_eq_add_neg, BitVec.add_assoc]
          · rw [step_save _ (by exact h.live)]
            refine prepend (off := 8) ?_ ?_
            · refine wrapper_step h.codeRights (prologue_mem (by simp [prologueOffsets, prologue]))
                (by simp [h.pc, BitVec.add_assoc]) h.live (by decide) (.scalar ⟨.push .r15, rfl⟩) rfl ?_
              apply stack_push_grant (offset := 2864) h.stackAccess _ (by decide)
              simp [Regs.get, Regs.set, BitVec.sub_eq_add_neg, BitVec.add_assoc]
            · rw [step_save _ (by exact h.live)]
              refine prepend (off := 10) ?_ ?_
              · refine wrapper_step h.codeRights (prologue_mem (by simp [prologueOffsets, prologue]))
                  (by simp [h.pc, BitVec.add_assoc]) h.live (by decide) (.scalar ⟨.bin .sub .q (.reg .rsp) (.imm 1320), rfl⟩) rfl ?_
                exact empty_data a
              · rw [step_reserve _ (by exact h.live)]
                refine prepend (off := 17) ?_ ?_
                · refine wrapper_step h.codeRights (prologue_mem (by simp [prologueOffsets, prologue]))
                    (by simp [h.pc, BitVec.add_assoc]) h.live (by decide) (.scalar ⟨.mov .q (.reg .rbx) (.reg .rdi), rfl⟩) rfl ?_
                  exact empty_data a
                · rw [step_move _ (by exact h.live)]
                  refine prepend (off := 20) ?_ ?_
                  · refine wrapper_step h.codeRights (prologue_mem (by simp [prologueOffsets, prologue]))
                      (by simp [h.pc, BitVec.add_assoc]) h.live (by decide) (.scalar ⟨.mov .q (.reg .rbp) (.reg .rsi), rfl⟩) rfl ?_
                    exact empty_data a
                  · rw [step_move _ (by exact h.live)]
                    refine prepend (off := 23) ?_ ?_
                    · refine wrapper_step h.codeRights (prologue_mem (by simp [prologueOffsets, prologue]))
                        (by simp [h.pc, BitVec.add_assoc]) h.live (by decide) (.scalar ⟨.mov .q (.reg .r12) (.reg .rdx), rfl⟩) rfl ?_
                      exact empty_data a
                    · rw [step_move _ (by exact h.live)]
                      refine prepend (off := 26) ?_ ?_
                      · refine wrapper_step h.codeRights (prologue_mem (by simp [prologueOffsets, prologue]))
                          (by simp [h.pc, BitVec.add_assoc]) h.live (by decide) (.scalar ⟨.mov .q (.reg .r13) (.reg .rcx), rfl⟩) rfl ?_
                        exact empty_data a
                      · rw [step_move _ (by exact h.live)]
                        refine prepend (off := 29) ?_ ?_
                        · refine wrapper_step h.codeRights (prologue_mem (by simp [prologueOffsets, prologue]))
                            (by simp [h.pc, BitVec.add_assoc]) h.live (by decide) (.scalar ⟨.mov .q (.reg .r14) (.mem (adr .rbx 544)), rfl⟩) rfl ?_
                          simpa [Crypto.AES128CTR.X86_64.ctrAccesses, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Size.bytes, Regs.get,
                            loadWord, adr, Ea.addr, Ea.offset, Regs.get_set_same, Regs.get_set_ne, headerBuffer]
                            using read_data h.headerAccess 544 8 (show 552 ≤ 1064 from by decide)
                        · rw [step_loadWord _ (by exact h.live)]
                          refine prepend (off := 36) ?_ ?_
                          · refine wrapper_step h.codeRights (prologue_mem (by simp [prologueOffsets, prologue]))
                              (by simp [h.pc, BitVec.add_assoc]) h.live (by decide) (.scalar ⟨.mov .q (.reg .r15) (.mem (adr .r12 16)), rfl⟩) rfl ?_
                            simpa [Crypto.AES128CTR.X86_64.ctrAccesses, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Size.bytes, Regs.get,
                            loadWord, adr, Ea.addr, Ea.offset, Regs.get_set_same, Regs.get_set_ne, packetBuffer]
                            using read_data h.packetAccess 16 8 (show 24 ≤ packet.size from Nat.le_trans h.packetLayout.1 h.packetLayout.2.2.1)
                          · exact ⟨_, [], .nil _⟩

theorem prologue_path {base copy gcm : Val} {wc wg : UInt32} {a : Authority} {s : Cpu}
    {packet header key capacity} (h : Entry base copy gcm wc wg a s packet header key capacity) :
    ∃ events, WrapperPath base wc wg a s prologue events (executeLinear prologue s) := by
  obtain ⟨out, events, path⟩ := some_prologue_path h
  exact ⟨events, path.executes.symm ▸ path⟩

end Discv5.MessageDecrypt.X86_64
