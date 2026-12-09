import Proofs.Discv5IPFitsX86_64PublicCount

namespace Discv5.IPFits.X86_64
open X86
set_option maxRecDepth 6500
set_option maxHeartbeats 1800000

def prefixPrepObservations (initial : Cpu) : List Access :=
  [⟨sitePC initial.rip 39, 4, none, none⟩, ⟨sitePC initial.rip 40, 4, none, none⟩,
   ⟨sitePC initial.rip 41, 5, some (scratchWord initial 16, 8), none⟩]

theorem prepare_prefix_call_exact {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 39 s) {i : Nat} {counts : Counts} (args : LoopArgs initial s i counts) :
    ∃ t, Replay initial.rip (returnPC initial) s (prefixPrepObservations initial) t ∧ Cursor initial 42 t ∧
      LoopArgs initial t i counts ∧ t.regs.rdi = slotBase initial i + 0x58#64 ∧
      t.regs.rsi = candidateBase initial + 0x10#64 ∧
      t.regs.rdx.toNat = (policy initial).prefix (candidate initial) ∧ t.flags.df = s.flags.df := by
  obtain ⟨t, trace, run, next, argsT, left, right, bits, df, length⟩ := prepare_prefix_call entry cursor args
  obtain ⟨first, c40⟩ := cursor.leaReg (j := 40) entry .rdi .r13 0x58 4 (by decide) rfl rfl
  let a := moveValue s .rdi (s.regs.r13 + 0x58#64) (sitePC initial.rip 40)
  obtain ⟨second, c41⟩ := c40.leaReg (j := 41) entry .rsi .rbx 0x10 4 (by decide) rfl rfl
  let b := moveValue a .rsi (a.regs.rbx + 0x10#64) (sitePC initial.rip 41)
  have located : ({base := some .rsp, disp := 16} : Ea).addr b (b.rip + 5#64) = scratchWord initial 16 := by
    change b.regs.rsp + 0#64 + 16#64 = _
    have sp : b.regs.rsp = initial.regs.rsp - 88#64 := c41.sp
    rw [BitVec.add_zero, sp]
    rfl
  obtain ⟨third, c42⟩ := c41.loadWord (j := 42) entry .rdx {base := some .rsp, disp := 16}
    (scratchWord initial 16) 5 (by decide) rfl located rfl rfl
  have candidate := first.append (second.append third)
  have same := (run.same_length candidate (by simpa using length)).2
  rw [same] at run
  exact ⟨t, by simpa [prefixPrepObservations] using run, next, argsT, left, right, bits, df⟩

def prefixTestObservations (initial : Cpu) : List Access :=
  [⟨sitePC initial.rip 43, 3, none, none⟩, ⟨sitePC initial.rip 44, 2, none, none⟩]

theorem test_prefix_result_exact {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 43 s) {i : Nat} {counts : Counts} (args : LoopArgs initial s i counts)
    (answer : s.regs.rax = Discv5.Reference.prefixEqual (slot initial i).endpoint.byte
      (candidate initial).byte ((policy initial).prefix (candidate initial))) :
    ∃ t, Replay initial.rip (returnPC initial) s (prefixTestObservations initial) t ∧
      Cursor initial (if prefixMatches initial i then 45 else 57) t ∧
      LoopArgs initial t i counts ∧ t.flags.df = s.flags.df := by
  obtain ⟨t, trace, run, next, argsT, df, length⟩ := test_prefix_result entry cursor args answer
  let tested := (s.undefBit.snd.setFlags
    (Flags.logic .q (s.regs.rax &&& s.regs.rax) s.undefBit.fst s.flags)).setRip (sitePC initial.rip 44)
  have pc : s.rip + 3#64 = sitePC initial.rip 44 := by rw [cursor.here, next_pc _ 43 44 3 (by decide)]
  have effect : step (instructionAt 43) s = tested := by
    rw [show instructionAt 43 = ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ from rfl,
      step_test_reg_reg .q .rax .rax cursor.live]
    have full (value : Val) : value &&& 18446744073709551615#64 = value := BitVec.and_allOnes
    simp [tested, pc, Cpu.getReg, Cpu.undefBit, Oracle.draw, Cpu.setFlags, Cpu.setRip, Value.trunc, Size.mask,
      full, Regs.get]
  have ran := cursor.retireAt entry effect
  have c44 : Cursor initial 44 tested := cursor.keep rfl rfl rfl rfl
  obtain ⟨jump, _⟩ := c44.branchAt (yes := 57) (no := 45) entry .e 2 48
    (Cc.e.eval tested.flags) rfl rfl rfl rfl
  have ev : observe s (instructionAt 43) = ⟨sitePC initial.rip 43, 3, none, none⟩ := by
    change (⟨s.rip, 3, none, none⟩ : Access) = _
    rw [cursor.here]
  rw [ev] at ran
  have candidate := ran.append jump
  have same := (run.same_length candidate (by simpa using length)).2
  rw [same] at run
  exact ⟨t, by simpa [prefixTestObservations] using run, next, argsT, df⟩

theorem prefix_child_public {a b sa sb : Cpu} {i : Nat} (same : PublicEq a b)
    (ca : Cursor a 42 sa) (cb : Cursor b 42 sb)
    (leftA : sa.regs.rdi = slotBase a i + 0x58#64) (leftB : sb.regs.rdi = slotBase b i + 0x58#64)
    (rightA : sa.regs.rsi = candidateBase a + 0x10#64) (rightB : sb.regs.rsi = candidateBase b + 0x10#64)
    (bitsA : sa.regs.rdx.toNat = (policy a).prefix (candidate a))
    (bitsB : sb.regs.rdx.toNat = (policy b).prefix (candidate b)) :
    Discv5.Requirements.PrefixEqual.X86_64.PublicEq (entered a sa .subnetPrefix) (entered b sb .subnetPrefix) := by
  have geometry : slotBase a i = slotBase b i := by simp [slotBase, tableBase, same.stateBase]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change prefixTarget a.rip = prefixTarget b.rip
    rw [same.pc]
  · change sa.regs.rdi = sb.regs.rdi
    rw [leftA, leftB, geometry]
  · change sa.regs.rsi = sb.regs.rsi
    rw [rightA, rightB, same.candidateBase]
  · change sa.regs.rdx.toNat = sb.regs.rdx.toNat
    rw [bitsA, bitsB, same.policy, same.candidate]
  · change (entered a sa .subnetPrefix).regs.rsp = (entered b sb .subnetPrefix).regs.rsp
    rw [entry_stack ca, entry_stack cb]
    simp [stack, same.sp]
  · change returnPC (entered a sa .subnetPrefix) = returnPC (entered b sb .subnetPrefix)
    rw [entry_return ca, entry_return cb, same.pc]

theorem prefix_return_facts {g : Grants} {initial s t : Cpu} {i : Nat} {counts : Counts}
    (entry : Entry g initial) (cursor : Cursor initial 42 s) (args : LoopArgs initial s i counts)
    (mem : t.mem = (entered initial s .subnetPrefix).mem) (live : t.ms = none)
    (pc : t.rip = Discv5.Requirements.PrefixEqual.X86_64.returnPC (entered initial s .subnetPrefix))
    (sp : t.regs.rsp = (entered initial s .subnetPrefix).regs.rsp + 8#64)
    (saved : Discv5.Requirements.PrefixEqual.X86_64.SavedRegisters (entered initial s .subnetPrefix) t)
    (machine : Discv5.Requirements.PrefixEqual.X86_64.StableMachineState (entered initial s .subnetPrefix) t) :
    Cursor initial 43 t ∧ LoopArgs initial t i counts ∧ t.flags.df = s.flags.df := by
  have at43 := returned_cursor (site := .subnetPrefix) entry cursor mem live pc sp
  have scratch (off : Nat) (allowed : off = 0 ∨ off = 8 ∨ off = 16 ∨ off = 24) :
      t.mem.readSize .q (scratchWord initial (BitVec.ofNat 64 off)) =
        s.mem.readSize .q (scratchWord initial (BitVec.ofNat 64 off)) := by
    rw [mem]
    exact return_slot_keeps_scratch (site := .subnetPrefix) entry cursor off allowed
  have argsT : LoopArgs initial t i counts := by
    refine ⟨⟨saved.1.trans args.args.candidate, saved.2.1.trans args.args.bucket,
      saved.2.2.1.trans args.args.exclude, ?_⟩, saved.2.2.2.1.trans args.pointer,
      saved.2.2.2.2.1.trans args.remaining, ?_, ?_, ?_⟩
    · exact (scratch 24 (by simp)).trans args.args.state
    · exact (congrArg BitVec.toNat (scratch 16 (by simp))).trans args.prefixBits
    · exact (scratch 0 (by simp)).trans args.tableCount
    · exact (scratch 8 (by simp)).trans args.bucketCount
  exact ⟨at43, argsT, machine.2.1⟩

theorem call_prefix_paired {ga gb : Grants} {a b sa sb : Cpu} {i : Nat} {countsA countsB : Counts}
    (ea : Entry ga a) (eb : Entry gb b) (same : PublicEq a b) (listed : i < slots)
    (ca : Cursor a 42 sa) (cb : Cursor b 42 sb)
    (argsA : LoopArgs a sa i countsA) (argsB : LoopArgs b sb i countsB)
    (leftA : sa.regs.rdi = slotBase a i + 0x58#64) (leftB : sb.regs.rdi = slotBase b i + 0x58#64)
    (rightA : sa.regs.rsi = candidateBase a + 0x10#64) (rightB : sb.regs.rsi = candidateBase b + 0x10#64)
    (bitsA : sa.regs.rdx.toNat = (policy a).prefix (candidate a))
    (bitsB : sb.regs.rdx.toNat = (policy b).prefix (candidate b))
    (dfA : sa.flags.df = false) (dfB : sb.flags.df = false) :
    ∃ ta tb trace, Replay a.rip (returnPC a) sa trace ta ∧ Replay b.rip (returnPC b) sb trace tb ∧
      Cursor a 43 ta ∧ Cursor b 43 tb ∧ LoopArgs a ta i countsA ∧ LoopArgs b tb i countsB ∧
      ta.flags.df = false ∧ tb.flags.df = false ∧
      ta.regs.rax = Discv5.Reference.prefixEqual (slot a i).endpoint.byte (candidate a).byte ((policy a).prefix (candidate a)) ∧
      tb.regs.rax = Discv5.Reference.prefixEqual (slot b i).endpoint.byte (candidate b).byte ((policy b).prefix (candidate b)) := by
  let childA := entered a sa .subnetPrefix
  let childB := entered b sb .subnetPrefix
  have validA := prefix_child_entry ea ca listed leftA rightA bitsA dfA
  have validB := prefix_child_entry eb cb listed leftB rightB bitsB dfB
  have pub := prefix_child_public same ca cb leftA leftB rightA rightB bitsA bitsB
  obtain ⟨ta, tb, trace, runA, runB, memA, memB, liveA, liveB, pcA, pcB, spA, spB,
    savedA, savedB, machineA, machineB, answerA, answerB⟩ :=
    PrefixCall.paired_runs X86_64.discv5_prefix_equal.equal ea eb (firstA := childA) (firstB := childB)
      rfl rfl validA validB pub
  obtain ⟨ca43, argsTA, clearA⟩ := prefix_return_facts ea ca argsA memA liveA pcA spA savedA machineA
  obtain ⟨cb43, argsTB, clearB⟩ := prefix_return_facts eb cb argsB memB liveB pcB spB savedB machineB
  have sameCall : (⟨sitePC a.rip 42, 5, none, some ((stack a).base, 8)⟩ : Access) =
      ⟨sitePC b.rip 42, 5, none, some ((stack b).base, 8)⟩ := by
    simp [stack, same.pc, same.sp]
  refine ⟨ta, tb, ⟨sitePC a.rip 42, 5, none, some ((stack a).base, 8)⟩ :: trace,
    (entry_call ea .subnetPrefix ca).append runA, ?_, ca43, cb43, argsTA, argsTB,
    clearA.trans dfA, clearB.trans dfB, ?_, ?_⟩
  · rw [sameCall]
    exact (entry_call eb .subnetPrefix cb).append runB
  · exact answerA.trans (prefix_child_result ea ca listed leftA rightA bitsA)
  · exact answerB.trans (prefix_child_result eb cb listed leftB rightB bitsB)

theorem prefix_gate_paired {ga gb : Grants} {a b sa sb : Cpu} {i : Nat} {countsA countsB : Counts}
    (ea : Entry ga a) (eb : Entry gb b) (same : PublicEq a b) (listed : i < slots)
    (ca : Cursor a 39 sa) (cb : Cursor b 39 sb)
    (argsA : LoopArgs a sa i countsA) (argsB : LoopArgs b sb i countsB)
    (dfA : sa.flags.df = false) (dfB : sb.flags.df = false) :
    ∃ ta tb trace, Replay a.rip (returnPC a) sa trace ta ∧ Replay b.rip (returnPC b) sb trace tb ∧
      Cursor a (if prefixMatches a i then 45 else 57) ta ∧
      Cursor b (if prefixMatches b i then 45 else 57) tb ∧
      LoopArgs a ta i countsA ∧ LoopArgs b tb i countsB ∧ ta.flags.df = false ∧ tb.flags.df = false := by
  obtain ⟨ua, prepA, ca42, argA, leftA, rightA, bitsA, clearA⟩ := prepare_prefix_call_exact ea ca argsA
  obtain ⟨ub, prepB, cb42, argB, leftB, rightB, bitsB, clearB⟩ := prepare_prefix_call_exact eb cb argsB
  obtain ⟨va, vb, called, callA, callB, ca43, cb43, argVA, argVB, dfVA, dfVB, ansA, ansB⟩ :=
    call_prefix_paired ea eb same listed ca42 cb42 argA argB leftA leftB rightA rightB bitsA bitsB
      (clearA.trans dfA) (clearB.trans dfB)
  obtain ⟨ta, testA, nextA, argTA, dfTA⟩ := test_prefix_result_exact ea ca43 argVA ansA
  obtain ⟨tb, testB, nextB, argTB, dfTB⟩ := test_prefix_result_exact eb cb43 argVB ansB
  have prepEq : prefixPrepObservations a = prefixPrepObservations b := by
    simp [prefixPrepObservations, scratchWord, same.pc, same.sp]
  have testEq : prefixTestObservations a = prefixTestObservations b := by
    simp [prefixTestObservations, same.pc]
  refine ⟨ta, tb, prefixPrepObservations a ++ called ++ prefixTestObservations a,
    (prepA.append callA).append testA, ?_, nextA, nextB, argTA, argTB, dfTA.trans dfVA, dfTB.trans dfVB⟩
  rw [prepEq, testEq]
  exact (prepB.append callB).append testB

end Discv5.IPFits.X86_64
