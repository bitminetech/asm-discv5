import ImportedProofs.Discv5ReseedRISCV64.Sail

namespace Discv5.Reseed.RISCV64
open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort

set_option maxRecDepth 4096

/-- The modeled instruction and its ordinary RAM accesses leave Sail
output, tags, choice state and the harness cycle counter unchanged. -/
structure NativeEffects (before after : RegisterMachine) : Prop where
  output : after.sailOutput = before.sailOutput
  tags : after.tags = before.tags
  choice : after.choiceState = before.choiceState
  counter : after.cycleCount = before.cycleCount

theorem NativeEffects.refl (m : RegisterMachine) : NativeEffects m m := ⟨rfl,rfl,rfl,rfl⟩

theorem NativeEffects.trans {a b c : RegisterMachine} (left : NativeEffects a b)
    (right : NativeEffects b c) : NativeEffects a c :=
  ⟨right.output.trans left.output,right.tags.trans left.tags,
    right.choice.trans left.choice,right.counter.trans left.counter⟩

theorem NativeEffects.next (m : RegisterMachine) (pc : Addr) :
    NativeEffects m (setNextPC m pc) := ⟨rfl,rfl,rfl,rfl⟩

theorem NativeEffects.pc (m : RegisterMachine) (pc : Addr) :
    NativeEffects m (setPC m pc) := ⟨rfl,rfl,rfl,rfl⟩

theorem NativeEffects.gpr (m : RegisterMachine) (r : Reg) (value : Addr) :
    NativeEffects m (writeGpr m r value) := by
  unfold writeGpr
  split <;> exact ⟨rfl,rfl,rfl,rfl⟩

/-- The privilege-sensitive JALR branch uses the Linux task's actual
Zicfilp-disabled profile. Arithmetic and the PC update use the same Sail
semantics as the pinned SHA path. -/
theorem retireUserReturn (m : RegisterMachine) (s : CPU) (registers : RegistersAgree m s)
    (bytes : Nat) (misaValue : Addr)
    (misa : m.regs.get? .misa = some misaValue)
    (compressed : _get_Misa_C misaValue = 1#1)
    (landing : (currentlyEnabled .Ext_Zicfilp).run (setNextPC m (s.advance bytes).pc) =
      .ok false (setNextPC m (s.advance bytes).pc)) :
    ∃ out, (retireScalar bytes (.JALR (0, .Regidx 1, .Regidx 0))).run m = .ok true out ∧
      RegistersAgree out ((⟨.ret, bytes⟩ : Instruction).step s) ∧
      out.mem = m.mem ∧ SystemRegistersAgree m out ∧ NativeEffects m out ∧
      NoRedirect (setNextPC m (s.advance bytes).pc) (.JALR (0, .Regidx 1, .Regidx 0)) := by
  let seqPC := (s.advance bytes).pc
  let dest := s.reg 1 &&& ~~~(1 : Addr)
  let next := setNextPC m seqPC
  have knownMisa : next.regs.get? .misa = some misaValue := by
    simpa [next, setNextPC, Std.ExtDHashMap.get?_insert] using misa
  have ready : RegistersAgree next s := registers.next _
  have run := run_JALR next s ready 0 1 0 seqPC misaValue (lookup_setNextPC m seqPC)
    knownMisa compressed landing
  have reduced : (executeSupported (.JALR (0, .Regidx 1, .Regidx 0))).run next =
      .ok (.Retire_Success ()) (setNextPC next dest) := by
    simpa [executeSupported, executeScalar, writeGpr, dest] using run
  refine ⟨setPC (setNextPC next dest) dest, ?_, (ready.next dest).setPC dest, rfl,
    ((SystemRegistersAgree.setNextPC m seqPC).trans (SystemRegistersAgree.setNextPC next dest)).trans
        (SystemRegistersAgree.setPC _ dest), ⟨rfl,rfl,rfl,rfl⟩, noRedirect_of_success reduced⟩
  exact run_retireScalar m _ s registers bytes _ dest reduced (lookup_setNextPC next dest)

theorem retireDirectCall (m : RegisterMachine) (s : CPU) (registers : RegistersAgree m s)
    (imm : BitVec 21) (misaValue : Addr)
    (misa : m.regs.get? .misa = some misaValue)
    (compressed : _get_Misa_C misaValue = 1#1)
    (aligned : Sail.BitVec.access (s.pc + imm.signExtend 64) 0 = 0#1) :
    let dest := s.pc + imm.signExtend 64
    let expected := { (s.advance 4).put 1 (s.advance 4).pc with pc := dest }
    ∃ out, (retireScalar 4 (.JAL (imm, .Regidx 1))).run m = .ok true out ∧
      RegistersAgree out expected ∧ out.mem = m.mem ∧ SystemRegistersAgree m out ∧ NativeEffects m out := by
  dsimp only
  let seqPC := (s.advance 4).pc
  let dest := s.pc + imm.signExtend 64
  let next := setNextPC m seqPC
  let action := writeGpr (setNextPC next dest) 1 seqPC
  have knownMisa : next.regs.get? .misa = some misaValue := by
    simpa [next, setNextPC, Std.ExtDHashMap.get?_insert] using misa
  have ready : RegistersAgree next s := registers.next _
  have run := run_JAL next s ready 1 imm seqPC misaValue (lookup_setNextPC m seqPC)
    aligned knownMisa compressed
  have executed : (executeSupported (.JAL (imm, .Regidx 1))).run next =
      .ok (.Retire_Success ()) action := run
  have target : action.regs.get? .nextPC = some dest := by
    simp [action]
  refine ⟨setPC action dest, run_retireScalar m _ s registers 4 _ dest executed target, ?_, writeGpr_mem _ _ _, ?_, ?_⟩
  · have write := (ready.next dest).put 1 seqPC
    exact write.setPC dest
  · exact (((SystemRegistersAgree.setNextPC m seqPC).trans
      (SystemRegistersAgree.setNextPC next dest)).trans
      (SystemRegistersAgree.writeGpr (setNextPC next dest) 1 seqPC)).trans
      (SystemRegistersAgree.setPC action dest)
  · exact ((NativeEffects.next m seqPC).trans (NativeEffects.next next dest)).trans
      ((NativeEffects.gpr (setNextPC next dest) 1 seqPC).trans (NativeEffects.pc action dest))

theorem retireGprEffects (m : RegisterMachine) (s : CPU) (agree : RegistersAgree m s)
    (bytes : Nat) (ast : instruction) (r : Reg) (value : Addr)
    (executed : (executeSupported ast).run (setNextPC m (s.advance bytes).pc) =
      .ok (.Retire_Success ()) (writeGpr (setNextPC m (s.advance bytes).pc) r value)) :
    ∃ out, (retireScalar bytes ast).run m = .ok true out ∧
      RegistersAgree out ((s.advance bytes).put r value) ∧ out.mem = m.mem ∧
      SystemRegistersAgree m out ∧ NativeEffects m out := by
  let pc := (s.advance bytes).pc
  let before := setNextPC m pc
  let written := writeGpr before r value
  have ran := run_retireScalar m written s agree bytes ast pc executed (by simp [written,before])
  obtain ⟨out,witness,regs,mem,system⟩ := retireGpr m s agree bytes ast r value executed
  have same := (EStateM.Result.ok.inj (witness.symm.trans ran)).2
  refine ⟨out,witness,regs,mem,system,?_⟩
  rw [same]
  exact ((NativeEffects.next m pc).trans (NativeEffects.gpr before r value)).trans (NativeEffects.pc written pc)

private def nativeBranchForm : Branch → bop
  | .eq => .BEQ
  | .ne => .BNE
  | .ltu => .BLTU
  | .geu => .BGEU

theorem retireBranchEffects (m : RegisterMachine) (s : CPU) (h : RegistersAgree m s)
    (bytes : Nat) (test : Branch) (x y : Reg) (imm : BitVec 13) (misaValue : Addr)
    (haligned : Sail.BitVec.access (s.pc + imm.signExtend 64) 0 = 0#1)
    (hmisa : m.regs.get? .misa = some misaValue)
    (hzca : _get_Misa_C misaValue = 1#1) :
    let i : instruction := .BTYPE (imm, .Regidx y, .Regidx x, nativeBranchForm test)
    let op : Op := .branch test x y (imm.signExtend 64)
    ∃ m', (retireScalar bytes i).run m = .ok true m' ∧
      RegistersAgree m' ((⟨op, bytes⟩ : Instruction).step s) ∧ m'.mem = m.mem ∧ SystemRegistersAgree m m' ∧ NativeEffects m m' := by
  let seqPC := (s.advance bytes).pc
  let dst := s.pc + imm.signExtend 64
  let next := setNextPC m seqPC
  have hn : RegistersAgree next s := h.next _
  have he := run_BTYPE next s hn x y imm (nativeBranchForm test) misaValue haligned
    (by simpa [next,setNextPC,Std.ExtDHashMap.get?_insert] using hmisa) hzca
  have ev :
      branchTaken (nativeBranchForm test) (s.reg x) (s.reg y) = test.taken (s.reg x) (s.reg y) := by
    cases test <;> rfl
  rw [ev] at he
  change ∃ m', _ ∧ RegistersAgree m' ((⟨.branch test x y (imm.signExtend 64), bytes⟩ :
    Instruction).step s) ∧ m'.mem = m.mem ∧ SystemRegistersAgree m m' ∧ NativeEffects m m'
  by_cases ht : test.taken (s.reg x) (s.reg y) = true
  · simp only [ht, if_true] at he
    refine ⟨setPC (setNextPC next dst) dst, ?_, ?_, rfl, ?_, ⟨rfl,rfl,rfl,rfl⟩⟩
    · exact run_retireScalar m _ s h bytes _ dst he (lookup_setNextPC next dst)
    · exact (hn.next dst).setPC dst
        |> fun hfinal => by simpa only [Instruction.step, ht, if_true] using hfinal
    · exact ((SystemRegistersAgree.setNextPC m seqPC).trans
        (SystemRegistersAgree.setNextPC next dst)).trans (SystemRegistersAgree.setPC _ dst)
  · simp only [ht] at he
    refine ⟨setPC next seqPC, ?_, ?_, rfl, ?_, ⟨rfl,rfl,rfl,rfl⟩⟩
    · exact run_retireScalar m _ s h bytes _ seqPC he (lookup_setNextPC m seqPC)
    · exact hn.setPC seqPC
        |> fun hfinal => by simpa only [Instruction.step, ht, if_false] using hfinal
    · exact (SystemRegistersAgree.setNextPC m seqPC).trans (SystemRegistersAgree.setPC _ seqPC)

theorem retireJumpEffects (m : RegisterMachine) (s : CPU) (h : RegistersAgree m s)
    (bytes : Nat) (imm : BitVec 21) (misaValue : Addr)
    (haligned : Sail.BitVec.access (s.pc + imm.signExtend 64) 0 = 0#1)
    (hmisa : m.regs.get? .misa = some misaValue)
    (hzca : _get_Misa_C misaValue = 1#1) :
    ∃ m', (retireScalar bytes (.JAL (imm, .Regidx 0))).run m = .ok true m' ∧
      RegistersAgree m' ((⟨.jump (imm.signExtend 64), bytes⟩ : Instruction).step s) ∧
      m'.mem = m.mem ∧ SystemRegistersAgree m m' ∧ NativeEffects m m' := by
  let seqPC := (s.advance bytes).pc
  let dst := s.pc + imm.signExtend 64
  let next := setNextPC m seqPC
  have hn : RegistersAgree next s := h.next _
  have he := run_JAL next s hn 0 imm seqPC misaValue (lookup_setNextPC m seqPC) haligned
    (by simpa [next,setNextPC,Std.ExtDHashMap.get?_insert] using hmisa) hzca
  refine ⟨setPC (setNextPC next dst) dst, ?_, (hn.next dst).setPC dst, rfl, ?_, ⟨rfl,rfl,rfl,rfl⟩⟩
  · apply run_retireScalar m _ s h bytes _ dst _ (lookup_setNextPC next dst)
    simpa [writeGpr] using he
  · exact ((SystemRegistersAgree.setNextPC m seqPC).trans
      (SystemRegistersAgree.setNextPC next dst)).trans (SystemRegistersAgree.setPC _ dst)

end Discv5.Reseed.RISCV64
