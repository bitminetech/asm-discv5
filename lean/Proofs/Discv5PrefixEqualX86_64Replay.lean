import Proofs.Discv5PrefixEqualX86_64
import Reference.Discv5PrefixEqual

namespace Discv5.Model.PrefixEqual.X86_64

open X86

set_option maxRecDepth 16384
set_option maxHeartbeats 400000

theorem Replay.trans {base : Val} {a b c : Cpu} {first second : List (Fin 24)}
    (head : Replay base a first b) (tail : Replay base b second c) :
    Replay base a (first ++ second) c := by
  induction head with
  | done => exact tail
  | next site here running fetched _ ih => exact .next site here running fetched (ih tail)

theorem reads_append (s : Cpu) (head tail : List (Fin 24)) :
    dataReads s (head ++ tail) = dataReads s head ++ dataReads (executeSites head s) tail := by
  induction head generalizing s with
  | nil => rfl
  | cons site head ih =>
    simp only [List.cons_append, dataReads, ih, List.append_assoc]
    rfl

structure Cursor (base : Val) (site : Fin 24) (s : Cpu) : Prop where
  image : ImageLoaded base s.mem
  here : s.rip = sitePC base site
  live : s.ms = none

theorem Cursor.replay {base : Val} {site : Fin 24} {s : Cpu}
    (cursor : Cursor base site s) : Replay base s [site] (retire site s) :=
  .next site cursor.here cursor.live (fetch_instruction cursor.image site cursor.here) (.done _)

theorem Cursor.advance {base : Val} {site destination : Fin 24} {s next : Cpu}
    {regs : Regs} {ip : Val} (cursor : Cursor base site s)
    (effect : Effect s next regs ip) (atDest : ip = sitePC base destination) :
    Cursor base destination next :=
  ⟨effect.memory.symm ▸ cursor.image, effect.jump.trans atDest, effect.live⟩

theorem Cursor.forward {base : Val} {site destination : Fin 24} {s next : Cpu}
    {regs : Regs} {width : Nat} (cursor : Cursor base site s)
    (effect : Effect s next regs (s.rip + BitVec.ofNat 64 width))
    (adjacent : offsets[site.val]! + width = offsets[destination.val]!) :
    Cursor base destination next :=
  cursor.advance effect (by
    rw [cursor.here, sitePC, sitePC, BitVec.add_assoc, ← BitVec.ofNat_add, adjacent])

private theorem ordinary_step (site : Fin 24) (s : Cpu) (running : s.ms = none)
    (linear : site.val ∈ ([7, 8, 9, 16, 17, 20, 21, 22] : List Nat)) :
    let next := retire site s
    next.mem = s.mem ∧ next.ms = none ∧ next.rip = s.rip + BitVec.ofNat 64 (instructionAt site).len := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at linear
  rcases linear with r | r | r | r | r | r | r | r <;>
    simp [retire, instructionAt, r, instructions, step, Cpu.stopped, Op.lockIllegal, running,
      wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg,
      Cpu.setFlags, Cpu.undefBit, Cpu.setRip]

private theorem Cursor.linear {base : Val} {site nextSite : Fin 24} {s : Cpu}
    (cursor : Cursor base site s)
    (linear : site.val ∈ ([7, 8, 9, 16, 17, 20, 21, 22] : List Nat))
    (adjacent : offsets[site.val]! + (instructionAt site).len = offsets[nextSite.val]!) :
    Cursor base nextSite (retire site s) := by
  obtain ⟨memory, live, pc⟩ := ordinary_step site s cursor.live linear
  exact cursor.forward ⟨rfl, pc, memory, live⟩ adjacent

def clear (s : Cpu) : Prop := s.regs.r9.setWidth 32 = 0#32
def bits (s : Cpu) : Nat := s.regs.rdx.toNat

structure FullRound (s next : Cpu) : Prop where
  left : next.regs.rdi = s.regs.rdi + 1#64
  right : next.regs.rsi = s.regs.rsi + 1#64
  count : bits next = bits s - 8
  byteReads : dataReads s roundSites = [.inputByte s.regs.rdi, .inputByte s.regs.rsi]
  memory : next.mem = s.mem
  stack : next.regs.rsp = s.regs.rsp
  clearIff : clear next ↔ clear s ∧
    s.mem.read s.regs.rdi = s.mem.read s.regs.rsi

theorem setup_run {base : Val} {s : Cpu} (start : Cursor base 0 s) :
    let next := retire 0 s
    Replay base s setupSites next ∧ Cursor base 1 next ∧
      Effect s next {s.regs with r9 := 0} (s.rip + 3) := by
  have effect := setup_effect s start.live
  exact ⟨start.replay, start.forward effect rfl, effect⟩

private theorem guarded {base : Val} {s : Cpu} (start : Cursor base 1 s)
    (safe : canonical (sitePC base 11) = true) :
    let checked := retire 1 s
    let next := retire 2 checked
    (Replay base s [1, 2] next) ∧
    Effect s next s.regs (if bits s < 8 then sitePC base 11 else sitePC base 3) := by
  obtain ⟨compare, carry⟩ := compare_effect s start.live
  have one : Cursor base 2 (retire 1 s) := start.forward compare rfl
  have taken : (retire 1 s).rip + 27#64 = sitePC base 11 := by
    rw [one.here, sitePC, sitePC, BitVec.add_assoc]
    rfl
  have fall : (retire 1 s).rip + 2#64 = sitePC base 3 := by
    rw [one.here, sitePC, sitePC, BitVec.add_assoc]
    rfl
  have branch := low_branch_effect (retire 1 s) one.live (taken.symm ▸ safe)
  refine ⟨start.replay.trans one.replay, ?_⟩
  have joined := compare.trans branch
  have connected : (retire 1 s).regs = s.regs := compare.registers
  rw [connected, carry] at joined
  change Effect s (retire 2 (retire 1 s)) s.regs
    (if decide (s.regs.rdx.toNat < 8) then (retire 1 s).rip + 27#64
      else (retire 1 s).rip + 2#64) at joined
  rw [taken, fall] at joined
  simpa only [bits, decide_eq_true_eq] using joined

private theorem left_read (s : Cpu) :
    dataRead s 3 = some (.inputByte s.regs.rdi) := by
  change some (DataRead.inputByte (({ base := some .rdi } : Ea).addr s (s.rip + 3))) = _
  simp [Ea.addr, Ea.offset, Regs.get]

private theorem right_read (s : Cpu) :
    dataRead s 4 = some (.inputByte s.regs.rsi) := by
  change some (DataRead.inputByte (({ base := some .rsi } : Ea).addr s (s.rip + 4))) = _
  simp [Ea.addr, Ea.offset, Regs.get]

private theorem extend_eq {a b : BitVec 8} : a.setWidth 32 = b.setWidth 32 ↔ a = b := by
  constructor
  · intro h
    have known := congrArg (BitVec.setWidth 8) h
    change (a.setWidth 32).setWidth 8 = (b.setWidth 32).setWidth 8 at known
    rw [BitVec.setWidth_setWidth (by decide), BitVec.setWidth_setWidth (by decide)] at known
    exact known
  · exact congrArg (BitVec.setWidth 32)

theorem round_run {base : Val} {s : Cpu} (start : Cursor base 1 s)
    (large : 8 ≤ bits s) (canExit : canonical (sitePC base 11) = true)
    (canLoop : canonical (sitePC base 1) = true) :
    let next := executeSites roundSites s
    Replay base s roundSites next ∧ Cursor base 1 next ∧ FullRound s next := by
  let a := retire 2 (retire 1 s)
  let b := retire 3 a
  let c := retire 4 b
  let d := retire 5 c
  let e := retire 6 d
  let f := retire 7 e
  let g := retire 8 f
  let h := retire 9 g
  let next := retire 10 h
  have ⟨guardRun, guardEffect⟩ := guarded start canExit
  change Effect s a s.regs _ at guardEffect
  rw [if_neg (by omega : ¬ bits s < 8)] at guardEffect
  have ca : Cursor base 3 a := start.advance guardEffect rfl
  have efb := left_load_effect a ca.live
  have cb : Cursor base 4 b := ca.forward efb rfl
  have efc := right_load_effect b cb.live
  have cc : Cursor base 5 c := cb.forward efc rfl
  have efd := xor_effect c cc.live
  have cd : Cursor base 6 d := cc.forward efd rfl
  have efe := or_effect d cd.live
  have ce : Cursor base 7 e := cd.forward efe rfl
  have cf : Cursor base 8 f := ce.linear (by decide) rfl
  have cg : Cursor base 9 g := cf.linear (by decide) rfl
  have efh := advance_effect e ce.live
  change Effect e h _ _ at efh
  have ch : Cursor base 10 h := ce.forward efh rfl
  have destination : h.rip - 29#64 = sitePC base 1 := by
    rw [ch.here, sitePC, sitePC, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have efNext := jump_effect h ch.live (destination.symm ▸ canLoop)
  have cNext : Cursor base 1 next := ch.advance efNext destination
  have registers : next.regs =
      { s.regs with
        rax := ((s.mem.read s.regs.rdi ^^^ s.mem.read s.regs.rsi).setWidth 32).setWidth 64
        r8 := (s.mem.read s.regs.rsi).setWidth 64
        r9 := (s.regs.r9.setWidth 32 ||| (s.mem.read s.regs.rdi ^^^ s.mem.read s.regs.rsi).setWidth 32).setWidth 64
        rdi := s.regs.rdi + 1
        rsi := s.regs.rsi + 1
        rdx := s.regs.rdx - 8 } := by
    rw [efNext.registers, efh.registers, efe.registers, efd.registers, efc.registers,
      efb.registers, guardEffect.registers, efb.memory, guardEffect.memory]
    simp [← BitVec.setWidth_xor, BitVec.setWidth_or,
      BitVec.setWidth_setWidth (by decide : ¬ (64 < 8 ∧ 64 < 32))]
  have memory := (guardEffect.trans (efb.trans (efc.trans (efd.trans (efe.trans (efh.trans efNext)))))).memory
  refine ⟨guardRun.trans (ca.replay.trans (cb.replay.trans (cc.replay.trans (cd.replay.trans
    (ce.replay.trans (cf.replay.trans (cg.replay.trans ch.replay))))))), cNext, ?_⟩
  change FullRound s next
  refine ⟨by rw [registers]; rfl, by rw [registers]; rfl, ?_, ?_, memory, by rw [registers], ?_⟩
  · unfold bits
    rw [registers, BitVec.toNat_sub_of_le]
    · rfl
    · exact large
  · change (dataRead a 3).toList ++ (dataRead b 4).toList = _
    rw [left_read, right_read, efb.registers, guardEffect.registers]
    rfl
  · unfold clear
    rw [registers]
    simp [BitVec.setWidth_setWidth (by decide : ¬ (64 < 32 ∧ 64 < 32)), BitVec.or_eq_zero_iff,
      BitVec.setWidth_xor, BitVec.xor_eq_zero_iff, extend_eq]

def remainderEqual (s : Cpu) : Prop :=
  s.mem.read s.regs.rdi >>> (8 - bits s) = s.mem.read s.regs.rsi >>> (8 - bits s)

structure RemainderRound (s next : Cpu) : Prop where
  byteReads : dataReads s remainderSites = [.inputByte s.regs.rdi, .inputByte s.regs.rsi]
  memory : next.mem = s.mem
  stack : next.regs.rsp = s.regs.rsp
  clearIff : clear next ↔ clear s ∧ remainderEqual s

private theorem remainder_run {base : Val} {s : Cpu} (start : Cursor base 13 s)
    (small : bits s < 8) :
    let next := executeSites remainderSites s
    Replay base s remainderSites next ∧ Cursor base 20 next ∧ RemainderRound s next := by
  let a := retire 13 s
  let b := retire 14 a
  let c := retire 15 b
  let d := retire 16 c
  let e := retire 17 d
  let f := retire 18 e
  let next := retire 19 f
  have efa : Effect s a {s.regs with rax := (s.mem.read s.regs.rdi).setWidth 64} (s.rip + 3) :=
    left_load_effect s start.live
  have ca : Cursor base 14 a := start.forward efa rfl
  have efb : Effect a b {a.regs with r8 := (a.mem.read a.regs.rsi).setWidth 64} (a.rip + 4) :=
    right_load_effect a ca.live
  have cb : Cursor base 15 b := ca.forward efb rfl
  have efc : Effect b c {b.regs with rax := ((b.regs.rax ^^^ b.regs.r8).setWidth 32).setWidth 64}
      (b.rip + 3) := xor_effect b cb.live
  have cc : Cursor base 16 c := cb.forward efc rfl
  have cd : Cursor base 17 d := cc.linear (by decide) rfl
  have efe := shift_count_effect c cc.live
  change Effect c e _ _ at efe
  have ce : Cursor base 18 e := cc.forward efe rfl
  have eff := shift_effect e ce.live
  have cf : Cursor base 19 f := ce.forward eff rfl
  have efn : Effect f next {f.regs with r9 := ((f.regs.r9 ||| f.regs.rax).setWidth 32).setWidth 64}
      (f.rip + 3) := or_effect f cf.live
  have endCursor : Cursor base 20 next := cf.forward efn rfl
  have chain := efa.trans (efb.trans (efc.trans (efe.trans (eff.trans efn))))
  have shiftNat : (8#64 - s.regs.rdx).toNat = 8 - bits s := by
    rw [BitVec.toNat_sub_of_le]
    · rfl
    · exact Nat.le_of_lt small
  have shift : (((8#64 - s.regs.rdx).setWidth 32).setWidth 64).toNat % 32 = 8 - bits s := by
    simp only [BitVec.toNat_setWidth, shiftNat]
    omega
  refine ⟨start.replay.trans (ca.replay.trans (cb.replay.trans (cc.replay.trans (cd.replay.trans
    (ce.replay.trans cf.replay))))), endCursor, ?_⟩
  change RemainderRound s next
  refine ⟨?_, chain.memory, ?_, ?_⟩
  · have loadA : dataRead s 13 = some (.inputByte s.regs.rdi) := left_read s
    have loadB : dataRead a 14 = some (.inputByte a.regs.rsi) := right_read a
    change (dataRead s 13).toList ++ (dataRead a 14).toList = _
    rw [loadA, loadB, efa.registers]
    rfl
  · rw [efn.registers, eff.registers, efe.registers, efc.registers, efb.registers, efa.registers]
  · unfold clear remainderEqual
    rw [efn.registers, eff.registers, efe.registers, efc.registers, efb.registers, efa.registers,
      efa.memory]
    dsimp only
    rw [shift]
    simp only [BitVec.setWidth_or, ← BitVec.setWidth_xor,
      BitVec.setWidth_setWidth (by decide : ¬ (64 < 32 ∧ 64 < 32)),
      BitVec.setWidth_setWidth (by decide : ¬ (64 < 8 ∧ 64 < 32)), BitVec.setWidth_eq,
      BitVec.or_eq_zero_iff]
    rw [← BitVec.setWidth_ushiftRight (by decide : 8 ≤ 32),
      show (0#32) = (0#8).setWidth 32 from rfl, extend_eq,
      BitVec.ushiftRight_xor_distrib, BitVec.xor_eq_zero_iff]

structure Result (s final : Cpu) (condition : Prop) : Prop where
  live : final.ms = none
  memory : final.mem = s.mem
  stack : final.regs.rsp = s.regs.rsp + 8
  returned : final.rip = s.mem.readSize .q s.regs.rsp
  value : letI := Classical.propDecidable; final.regs.rax = if condition then 1 else 0

private theorem finish_run {base : Val} {s : Cpu} (start : Cursor base 20 s)
    (canReturn : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    let final := executeSites finishSites s
    Replay base s finishSites final ∧ Result s final (clear s) ∧
      dataReads s finishSites = [.returnWord s.regs.rsp] := by
  let a := retire 20 s
  let b := retire 21 a
  let c := retire 22 b
  have ca : Cursor base 21 a := start.linear (by decide) rfl
  have cb : Cursor base 22 b := ca.linear (by decide) rfl
  have cc : Cursor base 23 c := cb.linear (by decide) rfl
  have data : dataRead c 23 = some (.returnWord c.regs.rsp) := rfl
  have stackA : a.regs.rsp = s.regs.rsp := by
    change (step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s).regs.rsp = _
    simp [step, Cpu.stopped, Op.lockIllegal, start.live, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
      Cpu.setRip, Regs.get, Regs.set]
  have stackB : b.regs.rsp = a.regs.rsp := by
    change (step ⟨.bin .test .d (.reg .r9) (.reg .r9), 3⟩ a).regs.rsp = _
    simp [step, Cpu.stopped, Op.lockIllegal, ca.live, wellFormed2, Operand.isMem,
      Cpu.setFlags, Cpu.undefBit, Cpu.setRip]
  have stackC : c.regs.rsp = b.regs.rsp := by
    change (step ⟨.setcc .e (.reg .rax), 3⟩ b).regs.rsp = _
    simp [step, Cpu.stopped, Op.lockIllegal, cb.live, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Regs.set]
  have stack := stackC.trans (stackB.trans stackA)
  have finish := finish_effect s start.live canReturn
  classical
  refine ⟨start.replay.trans (ca.replay.trans (cb.replay.trans cc.replay)),
    ⟨finish.live, finish.memory, ?_, finish.jump, ?_⟩, ?_⟩
  · rw [finish.registers]
  · by_cases h : clear s <;> simpa [clear, h] using congrArg Regs.rax finish.registers
  · change (dataRead c 23).toList = _
    rw [data, stack]
    rfl

private theorem zero_guarded {base : Val} {s : Cpu} (start : Cursor base 11 s)
    (safe : canonical (sitePC base 20) = true) :
    let after := retire 12 (retire 11 s)
    Replay base s [11, 12] after ∧
      Effect s after s.regs (if s.regs.rdx = 0 then sitePC base 20 else sitePC base 13) := by
  obtain ⟨test, flag⟩ := test_count_effect s start.live
  have check : Cursor base 12 (retire 11 s) := start.forward test rfl
  have taken : (retire 11 s).rip + 24#64 = sitePC base 20 := by
    rw [check.here, sitePC, sitePC, BitVec.add_assoc]
    rfl
  have fall : (retire 11 s).rip + 2#64 = sitePC base 13 := by
    rw [check.here, sitePC, sitePC, BitVec.add_assoc]
    rfl
  have branch := zero_branch_effect _ check.live (taken.symm ▸ safe)
  have joined := test.trans branch
  have connected : (retire 11 s).regs = s.regs := test.registers
  rw [connected, flag] at joined
  change Effect s (retire 12 (retire 11 s)) s.regs
    (if decide (s.regs.rdx = 0#64) then (retire 11 s).rip + 24#64
      else (retire 11 s).rip + 2#64) at joined
  rw [taken, fall] at joined
  exact ⟨start.replay.trans check.replay, by simpa only [decide_eq_true_eq] using joined⟩

theorem end_run {base : Val} {s : Cpu} (start : Cursor base 1 s)
    (small : bits s < 8) (canExit : canonical (sitePC base 11) = true)
    (canFinish : canonical (sitePC base 20) = true)
    (canReturn : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    let sites := loopSites 0 (bits s != 0)
    ∃ final, Replay base s sites final ∧
      Result s final (clear s ∧ (bits s = 0 ∨ remainderEqual s)) ∧
      dataReads s sites = expectedReads s.regs.rdi s.regs.rsi s.regs.rsp
        (if bits s = 0 then 0 else 1) := by
  let a := retire 2 (retire 1 s)
  let b := retire 12 (retire 11 a)
  obtain ⟨headRun, ea⟩ := guarded start canExit
  change Effect s a _ _ at ea
  rw [if_pos small] at ea
  have ca : Cursor base 11 a := start.advance ea rfl
  obtain ⟨branchRun, eb⟩ := zero_guarded ca canFinish
  change Effect a b _ _ at eb
  have joined := ea.trans eb
  have same : b.regs = s.regs := joined.registers.trans ea.registers
  have headPath : Replay base s endGuardSites b := headRun.trans branchRun
  have reads : dataReads s endGuardSites = [] := rfl
  have returnPC : canonical (b.mem.readSize .q b.regs.rsp) = true := by rwa [joined.memory, same]
  classical
  by_cases empty : bits s = 0
  · have regZero : a.regs.rdx = 0 := by
      rw [ea.registers]
      exact BitVec.eq_of_toNat_eq empty
    rw [if_pos regZero] at eb
    have cb : Cursor base 20 b := ca.advance eb rfl
    obtain ⟨finish, final, data⟩ := finish_run cb returnPC
    have resultEq : clear b ↔ clear s ∧ (bits s = 0 ∨ remainderEqual s) := by
      simp [clear, same, empty]
    refine ⟨_, ?_, ⟨final.live, final.memory.trans joined.memory, ?_, ?_, ?_⟩, ?_⟩
    · simpa [loopSites, empty] using headPath.trans finish
    · simpa only [same] using final.stack
    · simpa only [same, joined.memory] using final.returned
    · rw [← propext resultEq]
      exact final.value
    · simp [loopSites, empty, reads_append, reads, show executeSites endGuardSites s = b from rfl,
        data, same, expectedReads]
  · have regNonzero : a.regs.rdx ≠ 0 := by
      intro z
      apply empty
      rw [ea.registers] at z
      simp [bits, z]
    rw [if_neg regNonzero] at eb
    have cb : Cursor base 13 b := ca.advance eb rfl
    let c := executeSites remainderSites b
    obtain ⟨tail, cc, rem⟩ := remainder_run cb (by simpa [bits, same] using small)
    obtain ⟨finish, final, data⟩ := finish_run cc
      (by simpa [rem.memory, rem.stack] using returnPC)
    have resultEq : clear c ↔ clear s ∧ (bits s = 0 ∨ remainderEqual s) := by
      have current := rem.clearIff
      change clear c ↔ _ at current
      rw [current, or_iff_right empty]
      simp [same, joined.memory, clear, remainderEqual, bits]
    refine ⟨_, ?_, ⟨final.live, final.memory.trans (rem.memory.trans joined.memory), ?_, ?_, ?_⟩, ?_⟩
    · simpa [loopSites, empty, List.append_assoc] using headPath.trans (tail.trans finish)
    · simpa only [rem.stack, same] using final.stack
    · simpa only [rem.stack, rem.memory, same, joined.memory] using final.returned
    · rw [← propext resultEq]
      exact final.value
    · simp [loopSites, empty, List.append_assoc, reads_append, reads,
        show executeSites endGuardSites s = b from rfl, rem.byteReads, data,
        rem.stack, same, expectedReads]

end Discv5.Model.PrefixEqual.X86_64
