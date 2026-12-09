import Proofs.Discv5IPFitsX86_64PublicCallees

namespace Discv5.IPFits.X86_64
open X86
open Discv5.IPLAN.X86_64 (sub_zf_q)
set_option maxRecDepth 6500
set_option maxHeartbeats 1800000

def prefix4Observations (initial : Cpu) : List Access :=
  [⟨sitePC initial.rip 22, 5, some (scratchWord initial 24, 8), none⟩,
   ⟨sitePC initial.rip 23, 7, some (stateBase initial + 0x818#64, 8), none⟩]

theorem load_prefix4_exact {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 22 s) (args : Arguments initial s) :
    ∃ t, Replay initial.rip (returnPC initial) s (prefix4Observations initial) t ∧
      Cursor initial 24 t ∧ Arguments initial t ∧
      t.regs.rax = stateBase initial ∧ t.regs.rcx = (policy initial).ipv4Prefix ∧
      t.flags.df = s.flags.df := by
  have address : ({base := some .rsp, disp := 24} : Ea).addr s (s.rip + 5#64) = scratchWord initial 24 := by
    change s.regs.rsp + 0#64 + 24#64 = _
    rw [BitVec.add_zero, cursor.sp]
    rfl
  obtain ⟨first, c23⟩ := cursor.loadWord (j := 23) entry .rax {base := some .rsp, disp := 24}
    (scratchWord initial 24) 5 (by decide) rfl address rfl rfl
  let u := moveValue s .rax (s.mem.readSize .q (scratchWord initial 24)) (sitePC initial.rip 23)
  have state : u.regs.rax = stateBase initial := args.state
  have policyAddress : ({base := some .rax, disp := 0x818} : Ea).addr u (u.rip + 7#64) = stateBase initial + 0x818#64 := by
    change u.regs.rax + 0#64 + 0x818#64 = _
    rw [BitVec.add_zero, state]
  obtain ⟨second, c24⟩ := c23.loadWord (j := 24) entry .rcx {base := some .rax, disp := 0x818}
    (stateBase initial + 0x818#64) 7 (by decide) rfl policyAddress rfl rfl
  let t := moveValue u .rcx (u.mem.readSize .q (stateBase initial + 0x818#64)) (sitePC initial.rip 24)
  have word := policy_word entry c23.memory (off := 16) (by decide)
  have addr : stateBase initial + 0x808#64 + BitVec.ofNat 64 16 = stateBase initial + 0x818#64 := by
    rw [BitVec.add_assoc]
    rfl
  rw [addr] at word
  refine ⟨t, by simpa only [prefix4Observations, List.cons_append, List.nil_append] using first.append second, c24, ?_, state, ?_, rfl⟩
  · exact ⟨args.candidate, args.bucket, args.exclude, args.state⟩
  · exact word

def selectObservations (initial : Cpu) : List Access :=
  [⟨sitePC initial.rip 24, 5, some (candidateBase initial + 8#64, 8), none⟩,
   ⟨sitePC initial.rip 25, 2, none, none⟩] ++
  if (candidate initial).family == 4 then [] else
    [⟨sitePC initial.rip 26, 7, some (stateBase initial + 0x820#64, 8), none⟩]

theorem select_prefix_exact {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 24 s) (args : Arguments initial s)
    (state : s.regs.rax = stateBase initial) (prefix4 : s.regs.rcx = (policy initial).ipv4Prefix) :
    ∃ t, Replay initial.rip (returnPC initial) s (selectObservations initial) t ∧
      Cursor initial 27 t ∧ Arguments initial t ∧ t.regs.rax = stateBase initial ∧
      t.regs.rcx.toNat = (policy initial).prefix (candidate initial) ∧ t.flags.df = s.flags.df := by
  let address := candidateBase initial + 8#64
  let compared := (s.setFlags (Flags.sub .q (s.mem.readSize .q address) 4 s.flags)).setRip (sitePC initial.rip 25)
  have located : ({base := some .rbx, disp := 8} : Ea).addr s (s.rip + 5#64) = address := by
    change s.regs.rbx + 0#64 + 8#64 = _
    rw [BitVec.add_zero, args.candidate]
  have effect : step (instructionAt 24) s = compared := by
    have cmp := step_cmp_mem_imm (s := s) (len := 5) .q {base := some .rbx, disp := 8} 4 cursor.live rfl
    rw [show instructionAt 24 = ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 8}) (.imm 4), 5⟩ from rfl, cmp]
    rw [located, cursor.here, next_pc _ 24 25 5 (by decide)]
    rfl
  have ran := cursor.retireAt entry effect
  have c25 : Cursor initial 25 compared := cursor.keep rfl rfl rfl rfl
  have family : s.mem.readSize .q address = (candidate initial).family := by
    have word := candidate_word entry cursor.memory (off := 0) (by decide)
    simpa [address, candidate, endpoint] using word
  have tested : Cc.e.eval compared.flags = ((candidate initial).family == 4) := by
    change (Flags.sub .q (s.mem.readSize .q address) 4 s.flags).zf = _
    rw [sub_zf_q, family]
  have event : observe s (instructionAt 24) = ⟨sitePC initial.rip 24, 5, some (address, 8), none⟩ := by
    change (⟨s.rip, 5, some (({base := some .rbx, disp := 8} : Ea).addr s (s.rip + 5#64), 8), none⟩ : Access) = _
    rw [located, cursor.here]
  rw [event] at ran
  cases four : ((candidate initial).family == 4) with
  | true =>
    obtain ⟨branch, c27⟩ := c25.branchAt (yes := 27) (no := 26) entry .e 2 7 true
      (tested.trans four) rfl rfl rfl
    refine ⟨_, ?_, c27, ⟨args.candidate, args.bucket, args.exclude, args.state⟩, state, ?_, rfl⟩
    · simpa only [selectObservations, four, if_true, if_false, address, List.cons_append, List.nil_append] using ran.append branch
    ·
      change s.regs.rcx.toNat = _
      rw [prefix4]
      simp only [Policy.prefix, four, if_true]
  | false =>
    obtain ⟨branch, c26⟩ := c25.branchAt (yes := 27) (no := 26) entry .e 2 7 false
      (tested.trans four) rfl rfl rfl
    let before := compared.setRip (sitePC initial.rip 26)
    have located6 : ({base := some .rax, disp := 0x820} : Ea).addr before (before.rip + 7#64) = stateBase initial + 0x820#64 := by
      change before.regs.rax + 0#64 + 0x820#64 = _
      rw [BitVec.add_zero]
      change s.regs.rax + 0x820#64 = _
      rw [state]
    obtain ⟨load, c27⟩ := c26.loadWord (j := 27) entry .rcx {base := some .rax, disp := 0x820}
      (stateBase initial + 0x820#64) 7 (by decide) rfl located6 rfl rfl
    have word := policy_word entry c26.memory (off := 24) (by decide)
    have addr : stateBase initial + 0x808#64 + BitVec.ofNat 64 24 = stateBase initial + 0x820#64 := by
      rw [BitVec.add_assoc]
      rfl
    rw [addr] at word
    refine ⟨_, ?_, c27, ⟨args.candidate, args.bucket, args.exclude, args.state⟩, state, ?_, rfl⟩
    · simpa only [selectObservations, four, if_true, if_false, address, List.cons_append, List.nil_append] using ran.append (branch.append load)
    · simp only [Policy.prefix, four, Bool.false_eq_true, if_false]
      exact congrArg BitVec.toNat word

def savePrefixObservations (initial : Cpu) : List Access :=
  [⟨sitePC initial.rip 27, 5, none, some (scratchWord initial 16, 8)⟩]

theorem save_prefix_exact {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 27 s) (args : Arguments initial s)
    (state : s.regs.rax = stateBase initial)
    (bits : s.regs.rcx.toNat = (policy initial).prefix (candidate initial)) :
    ∃ t, Replay initial.rip (returnPC initial) s (savePrefixObservations initial) t ∧
      Cursor initial 28 t ∧ Arguments initial t ∧ t.regs.rax = stateBase initial ∧
      (t.mem.readSize .q (scratchWord initial 16)).toNat = (policy initial).prefix (candidate initial) ∧
      t.flags.df = s.flags.df := by
  obtain ⟨t, trace, run, c28, argsT, stateT, bitsT, df, length⟩ := save_prefix entry cursor args state bits
  have located : ({base := some .rsp, disp := 16} : Ea).addr s (s.rip + 5#64) = scratchWord initial 16 := by
    change s.regs.rsp + 0#64 + 16#64 = _
    rw [BitVec.add_zero, cursor.sp]
    rfl
  obtain ⟨store, _⟩ := cursor.storeReg (j := 28) entry .rcx {base := some .rsp, disp := 16}
    (scratchWord initial 16) 5 rfl located rfl rfl (workWord (off := 16) entry (by decide))
  have same := (run.same_length store (by simpa using length)).2
  rw [same] at run
  exact ⟨t, run, c28, argsT, stateT, bitsT, df⟩

def tableObservations (initial : Cpu) : List Access :=
  [⟨sitePC initial.rip 28, 7, none, none⟩, ⟨sitePC initial.rip 29, 6, none, none⟩]

theorem prepare_table_exact {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 28 s) (args : Arguments initial s)
    (state : s.regs.rax = stateBase initial)
    (bits : (s.mem.readSize .q (scratchWord initial 16)).toNat = (policy initial).prefix (candidate initial)) :
    ∃ t, Replay initial.rip (returnPC initial) s (tableObservations initial) t ∧
      Cursor initial 30 t ∧ Arguments initial t ∧ t.regs.r13 = tableBase initial ∧
      t.regs.r14 = BitVec.ofNat 64 slots ∧
      (t.mem.readSize .q (scratchWord initial 16)).toNat = (policy initial).prefix (candidate initial) ∧
      t.flags.df = s.flags.df := by
  let u := (s.setReg .q .r13 (tableBase initial)).setRip (sitePC initial.rip 29)
  have effective : ({base := some .rax, disp := 0x830} : Ea).offset s (s.rip + 7#64) = tableBase initial := by
    change s.regs.rax + 0#64 + 0x830#64 = _
    rw [BitVec.add_zero, state]
    rfl
  have lea : step (instructionAt 28) s = u := by
    rw [show instructionAt 28 = ⟨.lea .q .r13 {base := some .rax, disp := 0x830}, 7⟩ from rfl,
      step_lea .q .r13 _ cursor.live rfl, effective, cursor.here, next_pc _ 28 29 7 (by decide)]
    simp [u, Cpu.setReg, Cpu.setRip, Value.writeView_q]
  have first := cursor.retireAt entry lea
  have c29 : Cursor initial 29 u := cursor.keep rfl rfl rfl rfl
  let t := (u.setReg .d .r14 442).setRip (sitePC initial.rip 30)
  have move : step (instructionAt 29) u = t := by
    rw [show instructionAt 29 = ⟨.mov .d (.reg .r14) (.imm 442), 6⟩ from rfl,
      step_mov_reg_imm .d .r14 442 c29.live, c29.here, next_pc _ 29 30 6 (by decide)]
    rfl
  have second := c29.retireAt entry move
  have c30 : Cursor initial 30 t := c29.keep rfl rfl rfl rfl
  have e0 : observe s (instructionAt 28) = ⟨sitePC initial.rip 28, 7, none, none⟩ := by
    change (⟨s.rip, 7, none, none⟩ : Access) = _
    rw [cursor.here]
  have e1 : observe u (instructionAt 29) = ⟨sitePC initial.rip 29, 6, none, none⟩ := rfl
  have run := first.append second
  rw [e0, e1] at run
  exact ⟨t, by simpa [tableObservations] using run, c30,
    ⟨args.candidate, args.bucket, args.exclude, args.state⟩, rfl, rfl, bits, rfl⟩

def countInitObservations (initial : Cpu) : List Access :=
  [⟨sitePC initial.rip 30, 8, none, some (scratchWord initial 0, 8)⟩,
   ⟨sitePC initial.rip 31, 9, none, some (scratchWord initial 8, 8)⟩]

theorem initialize_counts_exact {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 30 s) :
    ∃ t, Replay initial.rip (returnPC initial) s (countInitObservations initial) t ∧
      Cursor initial 32 t ∧ t.regs = s.regs ∧
      t.mem.readSize .q (scratchWord initial 0) = 0 ∧
      t.mem.readSize .q (scratchWord initial 8) = 0 ∧
      t.mem.readSize .q (scratchWord initial 16) = s.mem.readSize .q (scratchWord initial 16) ∧
      t.mem.readSize .q (scratchWord initial 24) = s.mem.readSize .q (scratchWord initial 24) ∧
      t.flags.df = s.flags.df := by
  obtain ⟨t, trace, run, cursorT, regs, table, bucket, same16, same24, df, len⟩ := initialize_counts entry cursor
  obtain ⟨first, c31⟩ := store_zero (j := 31) entry cursor 0 8 rfl rfl (by decide)
  obtain ⟨second, _⟩ := store_zero (j := 32) entry c31 8 9 rfl rfl (by decide)
  have same := (run.same_length (first.append second) (by simpa using len)).2
  rw [same] at run
  exact ⟨t, by simpa [countInitObservations] using run, cursorT, regs, table, bucket, same16, same24, df⟩

def scanStartObservations (initial : Cpu) : List Access :=
  prefix4Observations initial ++ selectObservations initial ++ savePrefixObservations initial ++
    tableObservations initial ++ countInitObservations initial

theorem begin_scan_exact {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 22 s) (args : Arguments initial s) :
    ∃ t, Replay initial.rip (returnPC initial) s (scanStartObservations initial) t ∧ Cursor initial 32 t ∧
      ScanStart initial t ∧ t.flags.df = s.flags.df := by
  obtain ⟨a, first, c24, argsA, state, prefix4, dfA⟩ := load_prefix4_exact entry cursor args
  obtain ⟨b, second, c27, argsB, stateB, bits, dfB⟩ := select_prefix_exact entry c24 argsA state prefix4
  obtain ⟨c, third, c28, argsC, stateC, bitsC, dfC⟩ := save_prefix_exact entry c27 argsB stateB bits
  obtain ⟨d, fourth, c30, argsD, pointer, count, bitsD, dfD⟩ := prepare_table_exact entry c28 argsC stateC bitsC
  obtain ⟨t, fifth, c32, regs, table, bucket, same16, same24, dfT⟩ := initialize_counts_exact entry c30
  have argsT : Arguments initial t := by
    exact ⟨(congrArg (fun r : Regs => r.rbx) regs).trans argsD.candidate,
      (congrArg (fun r : Regs => r.rbp) regs).trans argsD.bucket,
      (congrArg (fun r : Regs => r.r12) regs).trans argsD.exclude, same24.trans argsD.state⟩
  refine ⟨t, ?_, c32, ⟨argsT, ?_, ?_, ?_, table, bucket⟩, dfT.trans (dfD.trans (dfC.trans (dfB.trans dfA)))⟩
  · simpa only [scanStartObservations, List.append_assoc] using first.append (second.append (third.append (fourth.append fifth)))
  · exact (congrArg (fun r : Regs => r.r13) regs).trans pointer
  · exact (congrArg (fun r : Regs => r.r14) regs).trans count
  · exact (congrArg BitVec.toNat same16).trans bitsD

theorem scanStartObservations_public {a b : Cpu} (same : PublicEq a b) :
    scanStartObservations a = scanStartObservations b := by
  have family : (candidate a).family = (candidate b).family := congrArg Endpoint.family same.candidate
  simp only [scanStartObservations, prefix4Observations, selectObservations, savePrefixObservations,
    tableObservations, countInitObservations, scratchWord, same.pc, same.sp, same.stateBase, same.candidateBase, family]

end Discv5.IPFits.X86_64
