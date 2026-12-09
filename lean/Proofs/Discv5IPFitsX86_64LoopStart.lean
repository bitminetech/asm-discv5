import Proofs.Discv5IPFitsX86_64Candidate

namespace Discv5.IPFits.X86_64

open X86
open Discv5.IPLAN.X86_64 (sub_zf_q)
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

/-- Load the state pointer and the IPv4 prefix while preparing the table scan. -/
theorem load_prefix4 {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 22 s) (args : Arguments initial s) :
    ∃ t trace, Replay initial.rip (returnPC initial) s trace t ∧
      Cursor initial 24 t ∧ Arguments initial t ∧
      t.regs.rax = stateBase initial ∧ t.regs.rcx = (policy initial).ipv4Prefix ∧
      t.flags.df = s.flags.df ∧ trace.length = 2 := by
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
  refine ⟨t, _, first.append second, c24, ?_, state, ?_, rfl, rfl⟩
  · exact ⟨args.candidate, args.bucket, args.exclude, args.state⟩
  · exact word

/-- Select the configured prefix length according to the candidate family. -/
theorem select_prefix {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 24 s) (args : Arguments initial s)
    (state : s.regs.rax = stateBase initial) (prefix4 : s.regs.rcx = (policy initial).ipv4Prefix) :
    ∃ t trace, Replay initial.rip (returnPC initial) s trace t ∧
      Cursor initial 27 t ∧ Arguments initial t ∧ t.regs.rax = stateBase initial ∧
      t.regs.rcx.toNat = (policy initial).prefix (candidate initial) ∧
      t.flags.df = s.flags.df ∧ trace.length ≤ 3 := by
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
  cases four : ((candidate initial).family == 4) with
  | true =>
    obtain ⟨branch, c27⟩ := c25.branchAt (yes := 27) (no := 26) entry .e 2 7 true
      (tested.trans four) rfl rfl rfl
    refine ⟨_, _, ran.append branch, c27, ⟨args.candidate, args.bucket, args.exclude, args.state⟩,
      state, ?_, rfl, by simp⟩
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
    refine ⟨_, _, ran.append (branch.append load), c27,
      ⟨args.candidate, args.bucket, args.exclude, args.state⟩, state, ?_, rfl, by simp⟩
    simp only [Policy.prefix, four, Bool.false_eq_true, if_false]
    exact congrArg BitVec.toNat word

theorem prepare_prefix {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 22 s) (args : Arguments initial s) :
    ∃ t trace, Replay initial.rip (returnPC initial) s trace t ∧
      Cursor initial 27 t ∧ Arguments initial t ∧ t.regs.rax = stateBase initial ∧
      t.regs.rcx.toNat = (policy initial).prefix (candidate initial) ∧
      t.flags.df = s.flags.df ∧ trace.length ≤ 5 := by
  obtain ⟨u, first, loaded, c24, argsU, state, prefix4, dfU, n⟩ := load_prefix4 entry cursor args
  obtain ⟨t, second, selected, c27, argsT, stateT, selectedBits, dfT, bound⟩ :=
    select_prefix entry c24 argsU state prefix4
  exact ⟨t, first ++ second, loaded.append selected, c27, argsT, stateT, selectedBits,
    dfT.trans dfU, by simp [n]; omega⟩

theorem save_prefix {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 27 s) (args : Arguments initial s)
    (state : s.regs.rax = stateBase initial)
    (bits : s.regs.rcx.toNat = (policy initial).prefix (candidate initial)) :
    ∃ t trace, Replay initial.rip (returnPC initial) s trace t ∧
      Cursor initial 28 t ∧ Arguments initial t ∧ t.regs.rax = stateBase initial ∧
      (t.mem.readSize .q (scratchWord initial 16)).toNat = (policy initial).prefix (candidate initial) ∧
      t.flags.df = s.flags.df ∧ trace.length = 1 := by
  have located : ({base := some .rsp, disp := 16} : Ea).addr s (s.rip + 5#64) = scratchWord initial 16 := by
    change s.regs.rsp + 0#64 + 16#64 = _
    rw [BitVec.add_zero, cursor.sp]
    rfl
  obtain ⟨store, c28⟩ := cursor.storeReg (j := 28) entry .rcx {base := some .rsp, disp := 16}
    (scratchWord initial 16) 5 rfl located rfl rfl (workWord (off := 16) entry (by decide))
  let t := {s with mem := s.mem.writeSize .q (scratchWord initial 16) s.regs.rcx, rip := sitePC initial.rip 28}
  have keep : t.mem.readSize .q (scratchWord initial 24) = s.mem.readSize .q (scratchWord initial 24) := by
    apply Discv5.Bucket.X86_64.read_word_unchanged
    intro k hk
    apply Discv5.Bucket.X86_64.writeN_outside
    intro i hi impossible
    change i < 8 at hi
    have ks : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    have is : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases ks with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases is with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [scratchWord] at impossible <;> bv_decide
  refine ⟨t, _, store, c28, ⟨args.candidate, args.bucket, args.exclude, keep.trans args.state⟩,
    state, ?_, rfl, rfl⟩
  change ((s.mem.writeSize .q (scratchWord initial 16) s.regs.rcx).readSize .q (scratchWord initial 16)).toNat = _
  rw [Discv5.Bucket.X86_64.read_write_word]
  exact bits

theorem prepare_table {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 28 s) (args : Arguments initial s)
    (state : s.regs.rax = stateBase initial)
    (bits : (s.mem.readSize .q (scratchWord initial 16)).toNat = (policy initial).prefix (candidate initial)) :
    ∃ t trace, Replay initial.rip (returnPC initial) s trace t ∧
      Cursor initial 30 t ∧ Arguments initial t ∧ t.regs.r13 = tableBase initial ∧
      t.regs.r14 = BitVec.ofNat 64 slots ∧
      (t.mem.readSize .q (scratchWord initial 16)).toNat = (policy initial).prefix (candidate initial) ∧
      t.flags.df = s.flags.df ∧ trace.length = 2 := by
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
  exact ⟨t, _, first.append second, c30, ⟨args.candidate, args.bucket, args.exclude, args.state⟩,
    rfl, rfl, bits, rfl, rfl⟩

theorem prepare_scan {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 22 s) (args : Arguments initial s) :
    ∃ t trace, Replay initial.rip (returnPC initial) s trace t ∧
      Cursor initial 30 t ∧ Arguments initial t ∧ t.regs.r13 = tableBase initial ∧
      t.regs.r14 = BitVec.ofNat 64 slots ∧
      (t.mem.readSize .q (scratchWord initial 16)).toNat = (policy initial).prefix (candidate initial) ∧
      t.flags.df = s.flags.df ∧ trace.length ≤ 8 := by
  obtain ⟨a, first, selected, c27, argsA, state, bits, dfA, n⟩ := prepare_prefix entry cursor args
  obtain ⟨b, second, saved, c28, argsB, stateB, bitsB, dfB, m⟩ := save_prefix entry c27 argsA state bits
  obtain ⟨t, third, table, c30, argsT, pointer, count, bitsT, dfT, k⟩ :=
    prepare_table entry c28 argsB stateB bitsB
  exact ⟨t, _, selected.append (saved.append table), c30, argsT, pointer, count, bitsT,
    dfT.trans (dfB.trans dfA), by simp only [List.length_append, m, k]; omega⟩

end Discv5.IPFits.X86_64
