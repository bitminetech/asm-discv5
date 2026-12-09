import Proofs.Discv5IPFitsX86_64PublicPrefix

namespace Discv5.IPFits.X86_64
open X86
set_option maxRecDepth 6500
set_option maxHeartbeats 1800000

theorem slotLAN_child_inputs {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 49 s) {i : Nat} (listed : i < slots)
    (argument : s.regs.rdi = slotBase initial i + 0x48#64) :
    IPLAN.X86_64.inputFamily (entered initial s .slotLAN) = (slot initial i).endpoint.family ∧
    IPLAN.X86_64.inputAddress (entered initial s .slotLAN) = (slot initial i).endpoint.address := by
  let first := entered initial s .slotLAN
  have matchEndpoint := slot_endpoint entry (entry_read_frame (site := .slotLAN) entry cursor) listed
  have input : first.regs.rdi = slotBase initial i + 0x48#64 := argument
  constructor
  · unfold IPLAN.X86_64.inputFamily
    rw [input]
    exact congrArg Endpoint.family matchEndpoint
  · have helper : IPLAN.X86_64.inputAddress first = (endpoint first.mem first.regs.rdi).address := by
      change (⟨first.mem.readSize .q (first.regs.rdi + 16#64), first.mem.readSize .q (first.regs.rdi + 16#64 + 8#64)⟩ : IPLAN.AddressBytes) =
        ⟨first.mem.readSize .q (first.regs.rdi + 16#64), first.mem.readSize .q (first.regs.rdi + 24#64)⟩
      rw [BitVec.add_assoc]
      rfl
    rw [helper, input]
    exact congrArg Endpoint.address matchEndpoint

theorem slotLAN_child_public {ga gb : Grants} {a b sa sb : Cpu} {i : Nat}
    (ea : Entry ga a) (eb : Entry gb b) (same : PublicEq a b) (listed : i < slots)
    (ca : Cursor a 49 sa) (cb : Cursor b 49 sb)
    (argA : sa.regs.rdi = slotBase a i + 0x48#64) (argB : sb.regs.rdi = slotBase b i + 0x48#64) :
    IPLAN.X86_64.PublicEq (entered a sa .slotLAN) (entered b sb .slotLAN) := by
  have geometry : slotBase a i = slotBase b i := by simp [slotBase, tableBase, same.stateBase]
  have item := same.slots i listed
  obtain ⟨familyA, bytesA⟩ := slotLAN_child_inputs ea ca listed argA
  obtain ⟨familyB, bytesB⟩ := slotLAN_child_inputs eb cb listed argB
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change lanTarget a.rip = lanTarget b.rip
    rw [same.pc]
  · change sa.regs.rdi = sb.regs.rdi
    rw [argA, argB, geometry]
  · rw [familyA, familyB, item]
  · rw [bytesA, bytesB, item]
  · change (entered a sa .slotLAN).regs.rsp = (entered b sb .slotLAN).regs.rsp
    rw [entry_stack ca, entry_stack cb]
    simp [stack, same.sp]
  · change returnPC (entered a sa .slotLAN) = returnPC (entered b sb .slotLAN)
    rw [entry_return ca, entry_return cb, same.pc]

theorem slotLAN_return_facts {g : Grants} {initial s t : Cpu} {i : Nat} {counts : Counts}
    (entry : Entry g initial) (cursor : Cursor initial 49 s) (args : LoopArgs initial s i counts)
    (mem : t.mem = (entered initial s .slotLAN).mem) (live : t.ms = none)
    (pc : t.rip = IPLAN.X86_64.continuation (entered initial s .slotLAN))
    (sp : t.regs.rsp = (entered initial s .slotLAN).regs.rsp + 8#64)
    (kept : IPLAN.X86_64.kept t = IPLAN.X86_64.kept (entered initial s .slotLAN)) :
    Cursor initial 50 t ∧ LoopArgs initial t i counts ∧ t.flags.df = s.flags.df := by
  have at50 := returned_cursor (site := .slotLAN) entry cursor mem live pc sp
  have scratch (off : Nat) (allowed : off = 0 ∨ off = 8 ∨ off = 16 ∨ off = 24) :
      t.mem.readSize .q (scratchWord initial (BitVec.ofNat 64 off)) =
        s.mem.readSize .q (scratchWord initial (BitVec.ofNat 64 off)) := by
    rw [mem]
    exact return_slot_keeps_scratch (site := .slotLAN) entry cursor off allowed
  have rbx := congrArg (fun c : Cpu => c.regs.rbx) kept
  have rbp := congrArg (fun c : Cpu => c.regs.rbp) kept
  have r12 := congrArg (fun c : Cpu => c.regs.r12) kept
  have r13 := congrArg (fun c : Cpu => c.regs.r13) kept
  have r14 := congrArg (fun c : Cpu => c.regs.r14) kept
  have df := congrArg (fun c : Cpu => c.flags.df) kept
  have argsT : LoopArgs initial t i counts := by
    refine ⟨⟨rbx.trans args.args.candidate, rbp.trans args.args.bucket, r12.trans args.args.exclude,
      (scratch 24 (by simp)).trans args.args.state⟩, r13.trans args.pointer, r14.trans args.remaining,
      (congrArg BitVec.toNat (scratch 16 (by simp))).trans args.prefixBits,
      (scratch 0 (by simp)).trans args.tableCount, (scratch 8 (by simp)).trans args.bucketCount⟩
  exact ⟨at50, argsT, df⟩

theorem call_slotLAN_paired {ga gb : Grants} {a b sa sb : Cpu} {i : Nat} {countsA countsB : Counts}
    (ea : Entry ga a) (eb : Entry gb b) (same : PublicEq a b) (listed : i < slots)
    (ca : Cursor a 49 sa) (cb : Cursor b 49 sb)
    (argsA : LoopArgs a sa i countsA) (argsB : LoopArgs b sb i countsB)
    (argA : sa.regs.rdi = slotBase a i + 0x48#64) (argB : sb.regs.rdi = slotBase b i + 0x48#64)
    (familyA : (slot a i).endpoint.family = (candidate a).family)
    (familyB : (slot b i).endpoint.family = (candidate b).family) :
    ∃ ta tb trace, Replay a.rip (returnPC a) sa trace ta ∧ Replay b.rip (returnPC b) sb trace tb ∧
      Cursor a 50 ta ∧ Cursor b 50 tb ∧ LoopArgs a ta i countsA ∧ LoopArgs b tb i countsB ∧
      ta.flags.df = sa.flags.df ∧ tb.flags.df = sb.flags.df ∧
      ta.regs.rax = IPLAN.reference (slot a i).endpoint.family (slot a i).endpoint.address ∧
      tb.regs.rax = IPLAN.reference (slot b i).endpoint.family (slot b i).endpoint.address := by
  let childA := entered a sa .slotLAN
  let childB := entered b sb .slotLAN
  obtain ⟨fA, bytesA⟩ := slotLAN_child_inputs ea ca listed argA
  obtain ⟨fB, bytesB⟩ := slotLAN_child_inputs eb cb listed argB
  have validA := slot_lan_entry ea ca listed argA (by rw [fA, familyA]; exact ea.candidateFamily)
  have validB := slot_lan_entry eb cb listed argB (by rw [fB, familyB]; exact eb.candidateFamily)
  have pub := slotLAN_child_public ea eb same listed ca cb argA argB
  obtain ⟨ta, tb, trace, runA, runB, memA, memB, liveA, liveB, pcA, pcB, spA, spB,
    keptA, keptB, answerA, answerB⟩ :=
    LANCall.paired_runs X86_64.discv5_ip_lan.equal ea eb (firstA := childA) (firstB := childB)
      rfl rfl validA validB pub
  obtain ⟨ca50, argsTA, clearA⟩ := slotLAN_return_facts ea ca argsA memA liveA pcA spA keptA
  obtain ⟨cb50, argsTB, clearB⟩ := slotLAN_return_facts eb cb argsB memB liveB pcB spB keptB
  have sameCall : (⟨sitePC a.rip 49, 5, none, some ((stack a).base, 8)⟩ : Access) =
      ⟨sitePC b.rip 49, 5, none, some ((stack b).base, 8)⟩ := by
    simp [stack, same.pc, same.sp]
  refine ⟨ta, tb, ⟨sitePC a.rip 49, 5, none, some ((stack a).base, 8)⟩ :: trace,
    (entry_call ea .slotLAN ca).append runA, ?_, ca50, cb50, argsTA, argsTB,
    clearA, clearB, ?_, ?_⟩
  · rw [sameCall]
    exact (entry_call eb .slotLAN cb).append runB
  · rw [answerA, fA, bytesA]
  · rw [answerB, fB, bytesB]

def lanPolicyObservations (initial : Cpu) : List Access :=
  [⟨sitePC initial.rip 45, 5, some (scratchWord initial 24, 8), none⟩,
   ⟨sitePC initial.rip 46, 8, some (stateBase initial + 0x828#64, 8), none⟩,
   ⟨sitePC initial.rip 47, 2, none, none⟩]

theorem test_lan_policy_exact {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 45 s) {i : Nat} {counts : Counts} (args : LoopArgs initial s i counts) :
    ∃ t, Replay initial.rip (returnPC initial) s (lanPolicyObservations initial) t ∧
      Cursor initial (if (policy initial).limitLAN then 52 else 48) t ∧
      LoopArgs initial t i counts ∧ t.flags.df = s.flags.df := by
  obtain ⟨t, trace, run, next, argsT, df, length⟩ := test_lan_policy entry cursor args
  have address : ({base := some .rsp, disp := 24} : Ea).addr s (s.rip + 5#64) = scratchWord initial 24 := by
    change s.regs.rsp + 0#64 + 24#64 = _
    rw [BitVec.add_zero, cursor.sp]
    rfl
  obtain ⟨load, c46⟩ := cursor.loadWord (j := 46) entry .rax {base := some .rsp, disp := 24}
    (scratchWord initial 24) 5 (by decide) rfl address rfl rfl
  let a := moveValue s .rax (s.mem.readSize .q (scratchWord initial 24)) (sitePC initial.rip 46)
  have state : a.regs.rax = stateBase initial := args.args.state
  let policyAddress := stateBase initial + 0x828#64
  have located : ({base := some .rax, disp := 0x828} : Ea).addr a (a.rip + 8#64) = policyAddress := by
    change a.regs.rax + 0#64 + 0x828#64 = _
    rw [BitVec.add_zero, state]
  let compared := (a.setFlags (Flags.sub .q (a.mem.readSize .q policyAddress) 0 a.flags)).setRip (sitePC initial.rip 47)
  have effect : step (instructionAt 46) a = compared := by
    rw [show instructionAt 46 = ⟨.bin .cmp .q (.mem {base := some .rax, disp := 0x828}) (.imm 0), 8⟩ from rfl,
      step_cmp_mem_imm .q _ 0 c46.live rfl, located, c46.here, next_pc _ 46 47 8 (by decide)]
    rfl
  have compare := c46.retireAt entry effect
  have c47 : Cursor initial 47 compared := c46.keep rfl rfl rfl rfl
  obtain ⟨jump, _⟩ := c47.branchAt (yes := 52) (no := 48) entry .ne 2 14
    (Cc.ne.eval compared.flags) rfl rfl rfl rfl
  have ev : observe a (instructionAt 46) = ⟨sitePC initial.rip 46, 8, some (policyAddress, 8), none⟩ := by
    change (⟨a.rip, 8, some (({base := some .rax, disp := 0x828} : Ea).addr a (a.rip + 8#64), 8), none⟩ : Access) = _
    rw [located]
    rfl
  rw [ev] at compare
  have candidate := load.append (compare.append jump)
  have same := (run.same_length candidate (by simpa using length)).2
  rw [same] at run
  exact ⟨t, by simpa [lanPolicyObservations, policyAddress] using run, next, argsT, df⟩

def lanResultObservations (initial : Cpu) : List Access :=
  [⟨sitePC initial.rip 50, 3, none, none⟩, ⟨sitePC initial.rip 51, 2, none, none⟩]

theorem test_slotLAN_result_exact {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 50 s) {i : Nat} {counts : Counts} (args : LoopArgs initial s i counts)
    (answer : s.regs.rax = IPLAN.reference (slot initial i).endpoint.family (slot initial i).endpoint.address) :
    ∃ t, Replay initial.rip (returnPC initial) s (lanResultObservations initial) t ∧
      Cursor initial (if (slot initial i).endpoint.isLAN then 57 else 52) t ∧
      LoopArgs initial t i counts ∧ t.flags.df = s.flags.df := by
  have truth : (s.regs.rax != 0) = (slot initial i).endpoint.isLAN := by
    rw [answer]
    unfold Endpoint.isLAN IPLAN.reference
    split <;> split <;> decide
  let tested := (s.undefBit.snd.setFlags
    (Flags.logic .q (s.regs.rax &&& s.regs.rax) s.undefBit.fst s.flags)).setRip (sitePC initial.rip 51)
  have pc : s.rip + 3#64 = sitePC initial.rip 51 := by
    rw [cursor.here]
    exact next_pc _ 50 51 3 (by decide)
  have effect : step (instructionAt 50) s = tested := by
    rw [show instructionAt 50 = ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ from rfl,
      step_test_reg_reg .q .rax .rax cursor.live]
    have full (value : Val) : value &&& 18446744073709551615#64 = value := BitVec.and_allOnes
    simp [tested, pc, Cpu.getReg, Cpu.undefBit, Oracle.draw, Cpu.setFlags, Cpu.setRip, Value.trunc, Size.mask,
      full, Regs.get]
  have test := cursor.retireAt entry effect
  have c51 : Cursor initial 51 tested := cursor.keep rfl rfl rfl rfl
  have decision : Cc.ne.eval tested.flags = (slot initial i).endpoint.isLAN := by
    change (!(Flags.logic .q (s.regs.rax &&& s.regs.rax) _ _).zf) = _
    have full (value : Val) : value &&& (18446744073709551615 : Val) = value := BitVec.and_allOnes
    simp only [Flags.logic, Flags.fromResult, Value.isZero, Value.trunc, Size.mask, BitVec.and_self, full]
    exact truth
  obtain ⟨jump, next⟩ := c51.branchAt (yes := 57) (no := 52) entry .ne 2 19
    (slot initial i).endpoint.isLAN decision rfl rfl rfl
  have ev : observe s (instructionAt 50) = ⟨sitePC initial.rip 50, 3, none, none⟩ := by
    change (⟨s.rip, 3, none, none⟩ : Access) = _
    rw [cursor.here]
  rw [ev] at test
  exact ⟨_, by simpa [lanResultObservations] using test.append jump, next,
    args.preserve rfl rfl rfl rfl rfl rfl, rfl⟩

theorem test_slotLAN_paired {ga gb : Grants} {a b sa sb : Cpu} {i : Nat} {countsA countsB : Counts}
    (ea : Entry ga a) (eb : Entry gb b) (same : PublicEq a b) (listed : i < slots)
    (ca : Cursor a 48 sa) (cb : Cursor b 48 sb)
    (argsA : LoopArgs a sa i countsA) (argsB : LoopArgs b sb i countsB)
    (familyA : (slot a i).endpoint.family = (candidate a).family)
    (familyB : (slot b i).endpoint.family = (candidate b).family) :
    ∃ ta tb trace, Replay a.rip (returnPC a) sa trace ta ∧ Replay b.rip (returnPC b) sb trace tb ∧
      Cursor a (if (slot a i).endpoint.isLAN then 57 else 52) ta ∧
      Cursor b (if (slot b i).endpoint.isLAN then 57 else 52) tb ∧
      LoopArgs a ta i countsA ∧ LoopArgs b tb i countsB ∧
      ta.flags.df = sa.flags.df ∧ tb.flags.df = sb.flags.df := by
  obtain ⟨prepA, ca49⟩ := ca.leaReg (j := 49) ea .rdi .r13 0x48 4 (by decide) rfl rfl
  obtain ⟨prepB, cb49⟩ := cb.leaReg (j := 49) eb .rdi .r13 0x48 4 (by decide) rfl rfl
  let ua := moveValue sa .rdi (sa.regs.r13 + 0x48#64) (sitePC a.rip 49)
  let ub := moveValue sb .rdi (sb.regs.r13 + 0x48#64) (sitePC b.rip 49)
  have argA : ua.regs.rdi = slotBase a i + 0x48#64 := congrArg (fun p : Val => p + 0x48#64) argsA.pointer
  have argB : ub.regs.rdi = slotBase b i + 0x48#64 := congrArg (fun p : Val => p + 0x48#64) argsB.pointer
  have argsUA : LoopArgs a ua i countsA := argsA.preserve rfl rfl rfl rfl rfl rfl
  have argsUB : LoopArgs b ub i countsB := argsB.preserve rfl rfl rfl rfl rfl rfl
  obtain ⟨va, vb, called, runA, runB, atA, atB, argsVA, argsVB, dfA, dfB, ansA, ansB⟩ :=
    call_slotLAN_paired ea eb same listed ca49 cb49 argsUA argsUB argA argB familyA familyB
  obtain ⟨ta, testA, nextA, argTA, dfTA⟩ := test_slotLAN_result_exact ea atA argsVA ansA
  obtain ⟨tb, testB, nextB, argTB, dfTB⟩ := test_slotLAN_result_exact eb atB argsVB ansB
  have samePrep : (⟨sitePC a.rip 48, 4, none, none⟩ : Access) = ⟨sitePC b.rip 48, 4, none, none⟩ := by rw [same.pc]
  have sameTest : lanResultObservations a = lanResultObservations b := by simp [lanResultObservations, same.pc]
  refine ⟨ta, tb, [⟨sitePC a.rip 48, 4, none, none⟩] ++ called ++ lanResultObservations a,
    (prepA.append runA).append testA, ?_, nextA, nextB, argTA, argTB, dfTA.trans dfA, dfTB.trans dfB⟩
  rw [samePrep, sameTest]
  exact (prepB.append runB).append testB

theorem slotLAN_gate_paired {ga gb : Grants} {a b sa sb : Cpu} {i : Nat} {countsA countsB : Counts}
    (ea : Entry ga a) (eb : Entry gb b) (same : PublicEq a b) (listed : i < slots)
    (ca : Cursor a 45 sa) (cb : Cursor b 45 sb)
    (argsA : LoopArgs a sa i countsA) (argsB : LoopArgs b sb i countsB)
    (familyA : (slot a i).endpoint.family = (candidate a).family)
    (familyB : (slot b i).endpoint.family = (candidate b).family) :
    ∃ ta tb trace, Replay a.rip (returnPC a) sa trace ta ∧ Replay b.rip (returnPC b) sb trace tb ∧
      Cursor a (if (policy a).limitLAN || !(slot a i).endpoint.isLAN then 52 else 57) ta ∧
      Cursor b (if (policy b).limitLAN || !(slot b i).endpoint.isLAN then 52 else 57) tb ∧
      LoopArgs a ta i countsA ∧ LoopArgs b tb i countsB ∧
      ta.flags.df = sa.flags.df ∧ tb.flags.df = sb.flags.df := by
  obtain ⟨ua, policyA, gateA, argA, dfA⟩ := test_lan_policy_exact ea ca argsA
  obtain ⟨ub, policyB, gateB, argB, dfB⟩ := test_lan_policy_exact eb cb argsB
  have samePolicy : lanPolicyObservations a = lanPolicyObservations b := by
    simp [lanPolicyObservations, scratchWord, same.pc, same.sp, same.stateBase]
  cases limit : (policy a).limitLAN with
  | true =>
    have limitB : (policy b).limitLAN = true := by rw [← same.policy]; exact limit
    have atA : Cursor a 52 ua := by simpa [limit] using gateA
    have atB : Cursor b 52 ub := by simpa [limitB] using gateB
    refine ⟨ua, ub, lanPolicyObservations a, policyA, ?_, ?_, ?_, argA, argB, dfA, dfB⟩
    · rw [samePolicy]; exact policyB
    · simpa [limit] using atA
    · simpa [limitB] using atB
  | false =>
    have limitB : (policy b).limitLAN = false := by rw [← same.policy]; exact limit
    have atA : Cursor a 48 ua := by simpa [limit] using gateA
    have atB : Cursor b 48 ub := by simpa [limitB] using gateB
    obtain ⟨ta, tb, trace, runA, runB, gateTA, gateTB, argsTA, argsTB, clearA, clearB⟩ :=
      test_slotLAN_paired ea eb same listed atA atB argA argB familyA familyB
    refine ⟨ta, tb, lanPolicyObservations a ++ trace, policyA.append runA, ?_, ?_, ?_,
      argsTA, argsTB, clearA.trans dfA, clearB.trans dfB⟩
    · rw [samePolicy]; exact policyB.append runB
    · cases h : (slot a i).endpoint.isLAN <;> simpa [limit, h] using gateTA
    · cases h : (slot b i).endpoint.isLAN <;> simpa [limitB, h] using gateTB

end Discv5.IPFits.X86_64
