import Proofs.Discv5IPFitsX86_64SlotLAN

namespace Discv5.IPFits.X86_64

open X86

set_option maxRecDepth 5000
set_option maxHeartbeats 300000

private theorem input_address_endpoint (s : Cpu) :
    IPLAN.X86_64.inputAddress s = (endpoint s.mem s.regs.rdi).address := by
  change (⟨s.mem.readSize .q (s.regs.rdi + 16#64), s.mem.readSize .q (s.regs.rdi + 16#64 + 8#64)⟩ : IPLAN.AddressBytes) =
    ⟨s.mem.readSize .q (s.regs.rdi + 16#64), s.mem.readSize .q (s.regs.rdi + 24#64)⟩
  have address : s.regs.rdi + 16#64 + 8#64 = s.regs.rdi + 24#64 := by
    rw [BitVec.add_assoc]
    rfl
  rw [address]

private theorem child_inputs (first : Cpu) (p : Val) (target : Endpoint)
    (input : first.regs.rdi = p) (matching : endpoint first.mem p = target) :
    IPLAN.X86_64.inputFamily first = target.family ∧ IPLAN.X86_64.inputAddress first = target.address := by
  constructor
  · unfold IPLAN.X86_64.inputFamily
    rw [input]
    exact congrArg Endpoint.family matching
  · rw [input_address_endpoint, input]
    exact congrArg Endpoint.address matching

theorem call_slot_lan {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 49 s) {i : Nat} {counts : Counts} (listed : i < slots)
    (args : LoopArgs initial s i counts) (argument : s.regs.rdi = slotBase initial i + 0x48#64)
    (sameFamily : (slot initial i).endpoint.family = (candidate initial).family) :
    ∃ t trace, Replay initial.rip (returnPC initial) s trace t ∧ Cursor initial 50 t ∧
      LoopArgs initial t i counts ∧ t.flags.df = s.flags.df ∧
      t.regs.rax = IPLAN.reference (slot initial i).endpoint.family (slot initial i).endpoint.address ∧
      trace.length ≤ 33 := by
  let first := entered initial s .slotLAN
  have endpointEq := slot_endpoint entry (entry_read_frame (site := .slotLAN) entry cursor) listed
  have input : first.regs.rdi = slotBase initial i + 0x48#64 := argument
  obtain ⟨family, bytes⟩ := child_inputs first _ _ input endpointEq
  have knownFamily : IPLAN.X86_64.inputFamily first = 4 ∨ IPLAN.X86_64.inputFamily first = 6 := by
    rw [family, sameFamily]
    exact entry.candidateFamily
  have child := slot_lan_entry entry cursor listed argument knownFamily
  have enteredRun := entry_call entry .slotLAN cursor
  obtain ⟨t, childTrace, ran, bound, mem, live, pc, sp, kept, result⟩ :=
    LANCall.run X86_64.discv5_ip_lan.equal entry (first := first) rfl child
  have c50 := returned_cursor (site := .slotLAN) entry cursor mem live pc sp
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
  refine ⟨t, _, enteredRun.append ran, c50, argsT, df, ?_, ?_⟩
  · rw [result, family, bytes]
  · simp only [List.length_append, List.length_cons, List.length_nil]
    omega

theorem test_slot_lan {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 48 s) {i : Nat} {counts : Counts} (listed : i < slots)
    (args : LoopArgs initial s i counts) (sameFamily : (slot initial i).endpoint.family = (candidate initial).family) :
    ∃ t trace, Replay initial.rip (returnPC initial) s trace t ∧
      Cursor initial (if (slot initial i).endpoint.isLAN then 57 else 52) t ∧
      LoopArgs initial t i counts ∧ t.flags.df = s.flags.df ∧ trace.length ≤ 36 := by
  obtain ⟨argument, c49⟩ := cursor.leaReg (j := 49) entry .rdi .r13 0x48 4 (by decide) rfl rfl
  let a := moveValue s .rdi (s.regs.r13 + 0x48#64) (sitePC initial.rip 49)
  have arg : a.regs.rdi = slotBase initial i + 0x48#64 :=
    congrArg (fun p : Val => p + 0x48#64) args.pointer
  have argsA : LoopArgs initial a i counts := args.preserve rfl rfl rfl rfl rfl rfl
  obtain ⟨u, childTrace, called, c50, argsU, dfU, result, bound⟩ :=
    call_slot_lan entry c49 listed argsA arg sameFamily
  have truth : (u.regs.rax != 0) = (slot initial i).endpoint.isLAN := by
    rw [result]
    unfold Endpoint.isLAN IPLAN.reference
    split <;> split <;> decide
  let tested := (u.undefBit.snd.setFlags
    (Flags.logic .q (u.regs.rax &&& u.regs.rax) u.undefBit.fst u.flags)).setRip (sitePC initial.rip 51)
  have pc : u.rip + 3#64 = sitePC initial.rip 51 := by
    rw [c50.here]
    exact next_pc _ 50 51 3 (by decide)
  have effect : step (instructionAt 50) u = tested := by
    rw [show instructionAt 50 = ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ from rfl,
      step_test_reg_reg .q .rax .rax c50.live]
    have full (value : Val) : value &&& 18446744073709551615#64 = value := BitVec.and_allOnes
    simp [tested, pc, Cpu.getReg, Cpu.undefBit, Oracle.draw, Cpu.setFlags, Cpu.setRip, Value.trunc, Size.mask,
      full, Regs.get]
  have test := c50.retireAt entry effect
  have c51 : Cursor initial 51 tested := c50.keep rfl rfl rfl rfl
  have decision : Cc.ne.eval tested.flags = (slot initial i).endpoint.isLAN := by
    change (!(Flags.logic .q (u.regs.rax &&& u.regs.rax) _ _).zf) = _
    have full (value : Val) : value &&& (18446744073709551615 : Val) = value := BitVec.and_allOnes
    simp only [Flags.logic, Flags.fromResult, Value.isZero, Value.trunc, Size.mask, BitVec.and_self, full]
    exact truth
  obtain ⟨jump, next⟩ := c51.branchAt (yes := 57) (no := 52) entry .ne 2 19
    (slot initial i).endpoint.isLAN decision rfl rfl rfl
  refine ⟨_, _, argument.append (called.append (test.append jump)), next,
    argsU.preserve rfl rfl rfl rfl rfl rfl, dfU, ?_⟩
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

theorem slot_lan_gate {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 45 s) {i : Nat} {counts : Counts} (listed : i < slots)
    (args : LoopArgs initial s i counts) (sameFamily : (slot initial i).endpoint.family = (candidate initial).family) :
    ∃ t trace, Replay initial.rip (returnPC initial) s trace t ∧
      Cursor initial (if (policy initial).limitLAN || !(slot initial i).endpoint.isLAN then 52 else 57) t ∧
      LoopArgs initial t i counts ∧ t.flags.df = s.flags.df ∧ trace.length ≤ 39 := by
  obtain ⟨a, first, policyRun, atPolicy, argsA, dfA, n⟩ := test_lan_policy entry cursor args
  cases limit : (policy initial).limitLAN with
  | true =>
    have done : Cursor initial 52 a := by simpa [limit] using atPolicy
    exact ⟨a, first, policyRun, by simpa [limit] using done, argsA, dfA, by omega⟩
  | false =>
    have at48 : Cursor initial 48 a := by simpa [limit] using atPolicy
    obtain ⟨t, second, lanRun, atLAN, argsT, dfT, bound⟩ := test_slot_lan entry at48 listed argsA sameFamily
    refine ⟨t, _, policyRun.append lanRun, ?_, argsT, dfT.trans dfA, ?_⟩
    · cases isLAN : (slot initial i).endpoint.isLAN <;> simpa [limit, isLAN] using atLAN
    · simp only [List.length_append, n]
      omega

private theorem prefix_budget {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (bits : s.regs.rdx.toNat = (policy initial).prefix (candidate initial)) :
    Discv5.Requirements.PrefixEqual.X86_64.retirementBudget (entered initial s .subnetPrefix) ≤ 176 := by
  change 10 * (s.regs.rdx.toNat / 8) + 9 + (if s.regs.rdx.toNat % 8 = 0 then 0 else 7) ≤ 176
  rw [bits]
  have fits := entry.prefixFits
  split <;> omega

theorem slot_matches_gate {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 32 s) {i : Nat} {counts : Counts} (listed : i < slots)
    (args : LoopArgs initial s i counts) (direction : s.flags.df = false) :
    ∃ t trace, Replay initial.rip (returnPC initial) s trace t ∧
      Cursor initial (if slotMatches (policy initial) (candidate initial) initial.regs.rcx (slot initial i)
        then 52 else 57) t ∧ LoopArgs initial t i counts ∧ t.flags.df = false ∧ trace.length ≤ 228 := by
  have decomposition : slotMatches (policy initial) (candidate initial) initial.regs.rcx (slot initial i) =
      (eligible initial i && prefixMatches initial i && ((policy initial).limitLAN || !(slot initial i).endpoint.isLAN)) := rfl
  obtain ⟨a, first, initialGate, atGate, argsA, dfA, n⟩ := slot_gate entry cursor listed args
  cases eligibleSlot : eligible initial i with
  | false =>
    have done : Cursor initial 57 a := by simpa [eligibleSlot] using atGate
    refine ⟨a, first, initialGate, ?_, argsA, dfA.trans direction, by omega⟩
    simpa [decomposition, eligibleSlot] using done
  | true =>
    have at39 : Cursor initial 39 a := by simpa [eligibleSlot] using atGate
    have equalFamily : (slot initial i).endpoint.family = (candidate initial).family := by
      have all := eligibleSlot
      simp only [eligible, Bool.and_eq_true] at all
      exact beq_iff_eq.mp all.2
    obtain ⟨b, second, prepared, c42, argsB, left, right, bits, dfB, m⟩ :=
      prepare_prefix_call entry at39 argsA
    have clear : b.flags.df = false := (dfB.trans dfA).trans direction
    have child := prefix_child_entry entry c42 listed left right bits clear
    have expected := prefix_child_result entry c42 listed left right bits
    have budget := prefix_budget entry bits
    obtain ⟨c, third, called, c43, argsC, dfC, output, k⟩ := call_prefix entry c42 argsB child
    obtain ⟨d, fourth, tested, atPrefix, argsD, dfD, l⟩ :=
      test_prefix_result entry c43 argsC (output.trans expected)
    cases matched : prefixMatches initial i with
    | false =>
      have done : Cursor initial 57 d := by simpa [matched] using atPrefix
      refine ⟨d, _, initialGate.append (prepared.append (called.append tested)), ?_, argsD,
        (dfD.trans (dfC.trans (dfB.trans dfA))).trans direction, ?_⟩
      · simpa [decomposition, eligibleSlot, matched] using done
      · simp only [List.length_append, m, k, l]
        omega
    | true =>
      have at45 : Cursor initial 45 d := by simpa [matched] using atPrefix
      obtain ⟨t, fifth, lan, atLAN, argsT, dfT, h⟩ := slot_lan_gate entry at45 listed argsD equalFamily
      refine ⟨t, _, initialGate.append (prepared.append (called.append (tested.append lan))), ?_, argsT,
        (dfT.trans (dfD.trans (dfC.trans (dfB.trans dfA)))).trans direction, ?_⟩
      · simpa [decomposition, eligibleSlot, matched] using atLAN
      · simp only [List.length_append, m, k, l]
        omega


end Discv5.IPFits.X86_64
