import Proofs.Discv5IPFitsX86_64PrefixCallGrants
import Proofs.Discv5IPFitsX86_64SlotLANCall

namespace Discv5.IPFits.X86_64
open X86 Discv5.Baseline
open Discv5.IPLAN.X86_64 (sub_zf_q)
set_option maxRecDepth 6500
set_option maxHeartbeats 3000000

theorem test_lan_policy_granted {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 45 s) {i : Nat} {counts : Counts} (args : LoopArgs initial s i counts) :
    ∃ t trace, Replay initial.rip (returnPC initial) s trace t ∧
      Cursor initial (if (policy initial).limitLAN then 52 else 48) t ∧
      LoopArgs initial t i counts ∧ t.flags.df = s.flags.df ∧ trace.length = 3 ∧ ∀ event ∈ trace, Granted g initial event := by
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
  have word := policy_word entry c46.memory (off := 32) (by decide)
  have addr : stateBase initial + 0x808#64 + BitVec.ofNat 64 32 = policyAddress := by
    rw [BitVec.add_assoc]
    rfl
  rw [addr] at word
  have tested : Cc.ne.eval compared.flags = (policy initial).limitLAN := by
    change (!(Flags.sub .q (a.mem.readSize .q policyAddress) 0 a.flags).zf) = _
    rw [sub_zf_q, word]
    rfl
  obtain ⟨jump, next⟩ := c47.branchAt (yes := 52) (no := 48) entry .ne 2 14
    (policy initial).limitLAN tested rfl rfl rfl
  refine ⟨_, _, load.append (compare.append jump), next,
    args.preserve rfl rfl rfl rfl rfl rfl, rfl, by simp, ?_⟩

  have firstGrant : Granted g initial ⟨sitePC initial.rip 45, 5, some (scratchWord initial 24, 8), none⟩ := by
    refine ⟨caller_code_grant entry 45, ?_, ?_⟩
    · intro p width same
      simp only [Option.some.injEq, Prod.mk.injEq] at same
      obtain ⟨rfl, rfl⟩ := same.symm
      apply read_grant entry
      right; right; right; right; left
      intro j fit
      exact workInside (workWord (off := 24) entry (by decide) j fit)
    · simp
  have secondGrant : Granted g initial (observe a (instructionAt 46)) := by
    change Granted g initial ⟨a.rip, 8, some (({base := some .rax, disp := 0x828} : Ea).addr a (a.rip + 8#64), 8), none⟩
    rw [located, c46.here]
    refine ⟨caller_code_grant entry 46, ?_, ?_⟩
    · intro p width same
      simp only [Option.some.injEq, Prod.mk.injEq] at same
      obtain ⟨rfl, rfl⟩ := same.symm
      apply read_grant entry
      right; right; left
      intro j fit
      have position : policyAddress + BitVec.ofNat 64 j = (policyLoan initial).base + BitVec.ofNat 64 (32+j) := by
        change stateBase initial + 0x828#64 + BitVec.ofNat 64 j =
          (stateBase initial + 0x808#64) + BitVec.ofNat 64 (32+j)
        bv_omega
      rw [position]
      exact Discv5.Bucket.X86_64.offset_in (policy_valid entry) (by change 32 + j < 40; omega)
    · simp
  intro event member
  simp only [List.mem_append, List.mem_singleton] at member
  rcases member with h | h | h
  · exact h ▸ firstGrant
  · exact h ▸ secondGrant
  · exact h ▸ no_data_grant entry 47

private theorem input_address_endpoint_grant (s : Cpu) :
    IPLAN.X86_64.inputAddress s = (endpoint s.mem s.regs.rdi).address := by
  change (⟨s.mem.readSize .q (s.regs.rdi + 16#64), s.mem.readSize .q (s.regs.rdi + 16#64 + 8#64)⟩ : IPLAN.AddressBytes) =
    ⟨s.mem.readSize .q (s.regs.rdi + 16#64), s.mem.readSize .q (s.regs.rdi + 24#64)⟩
  have address : s.regs.rdi + 16#64 + 8#64 = s.regs.rdi + 24#64 := by
    rw [BitVec.add_assoc]
    rfl
  rw [address]

private theorem child_inputs_grant (first : Cpu) (p : Val) (target : Endpoint)
    (input : first.regs.rdi = p) (matching : endpoint first.mem p = target) :
    IPLAN.X86_64.inputFamily first = target.family ∧ IPLAN.X86_64.inputAddress first = target.address := by
  constructor
  · unfold IPLAN.X86_64.inputFamily
    rw [input]
    exact congrArg Endpoint.family matching
  · rw [input_address_endpoint_grant, input]
    exact congrArg Endpoint.address matching

theorem call_slot_lan_granted {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 49 s) {i : Nat} {counts : Counts} (listed : i < slots)
    (args : LoopArgs initial s i counts) (argument : s.regs.rdi = slotBase initial i + 0x48#64)
    (sameFamily : (slot initial i).endpoint.family = (candidate initial).family) :
    ∃ t trace, Replay initial.rip (returnPC initial) s trace t ∧ Cursor initial 50 t ∧
      LoopArgs initial t i counts ∧ t.flags.df = s.flags.df ∧
      t.regs.rax = IPLAN.reference (slot initial i).endpoint.family (slot initial i).endpoint.address ∧
      trace.length ≤ 33 ∧ ∀ event ∈ trace, Granted g initial event := by
  let first := entered initial s .slotLAN
  have endpointEq := slot_endpoint entry (entry_read_frame (site := .slotLAN) entry cursor) listed
  have input : first.regs.rdi = slotBase initial i + 0x48#64 := argument
  obtain ⟨family, bytes⟩ := child_inputs_grant first _ _ input endpointEq
  have knownFamily : IPLAN.X86_64.inputFamily first = 4 ∨ IPLAN.X86_64.inputFamily first = 6 := by
    rw [family, sameFamily]
    exact entry.candidateFamily
  have child := slot_lan_entry entry cursor listed argument knownFamily
  have enteredRun := entry_call entry .slotLAN cursor
  have inputCovered : ∀ a, (IPLAN.X86_64.input first).Contains a →
      (candidateLoan initial).Contains a ∨ (tableLoan initial).Contains a := by
    intro a found
    right
    change (s.regs.rdi + 8#64).toNat ≤ a.toNat ∧ a.toNat < (s.regs.rdi + 8#64).toNat + 24 at found
    rw [argument, BitVec.add_assoc] at found
    change (slotBase initial i + BitVec.ofNat 64 80).toNat ≤ a.toNat ∧
      a.toNat < (slotBase initial i + BitVec.ofNat 64 80).toNat + 24 at found
    have inputStart := slot_point_nat entry (off := 80) listed (by decide)
    rw [inputStart] at found
    change (tableBase initial).toNat ≤ a.toNat ∧ a.toNat < (tableBase initial).toNat + slots * stride
    have table := table_valid entry
    change (tableBase initial).toNat + slots * stride ≤ 2^64 at table
    have bound : i * stride + 80 + 24 ≤ slots * stride := by
      simp only [slots, stride] at *
      omega
    omega
  obtain ⟨t, childTrace, ran, bound, mem, live, pc, sp, kept, result, granted⟩ :=
    LANCall.run_granted X86_64.discv5_ip_lan.equal entry (first := first) rfl child inputCovered
      (child_stack_covered cursor)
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
  refine ⟨t, _, enteredRun.append ran, c50, argsT, df, ?_, ?_, ?_⟩
  · rw [result, family, bytes]
  · simp only [List.length_append, List.length_cons, List.length_nil]
    omega

  · intro event member
    simp only [List.mem_append, List.mem_singleton] at member
    rcases member with h | h
    · exact h ▸ call_event_grant entry .slotLAN
    · exact granted event h

theorem test_slot_lan_granted {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 48 s) {i : Nat} {counts : Counts} (listed : i < slots)
    (args : LoopArgs initial s i counts) (sameFamily : (slot initial i).endpoint.family = (candidate initial).family) :
    ∃ t trace, Replay initial.rip (returnPC initial) s trace t ∧
      Cursor initial (if (slot initial i).endpoint.isLAN then 57 else 52) t ∧
      LoopArgs initial t i counts ∧ t.flags.df = s.flags.df ∧ trace.length ≤ 36 ∧ ∀ event ∈ trace, Granted g initial event := by
  obtain ⟨argument, c49⟩ := cursor.leaReg (j := 49) entry .rdi .r13 0x48 4 (by decide) rfl rfl
  let a := moveValue s .rdi (s.regs.r13 + 0x48#64) (sitePC initial.rip 49)
  have arg : a.regs.rdi = slotBase initial i + 0x48#64 :=
    congrArg (fun p : Val => p + 0x48#64) args.pointer
  have argsA : LoopArgs initial a i counts := args.preserve rfl rfl rfl rfl rfl rfl
  obtain ⟨u, childTrace, called, c50, argsU, dfU, result, bound, childGrant⟩ :=
    call_slot_lan_granted entry c49 listed argsA arg sameFamily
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
    argsU.preserve rfl rfl rfl rfl rfl rfl, dfU, ?_, ?_⟩
  · simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · have testedGrant : Granted g initial (observe u (instructionAt 50)) := by
      change Granted g initial ⟨u.rip, 3, none, none⟩
      rw [c50.here]
      exact no_data_grant entry 50
    intro event member
    simp only [List.mem_append, List.mem_singleton] at member
    rcases member with h | h | h | h
    · exact h ▸ no_data_grant entry 48
    · exact childGrant event h
    · exact h ▸ testedGrant
    · exact h ▸ no_data_grant entry 51

theorem slot_lan_gate_granted {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 45 s) {i : Nat} {counts : Counts} (listed : i < slots)
    (args : LoopArgs initial s i counts) (sameFamily : (slot initial i).endpoint.family = (candidate initial).family) :
    ∃ t trace, Replay initial.rip (returnPC initial) s trace t ∧
      Cursor initial (if (policy initial).limitLAN || !(slot initial i).endpoint.isLAN then 52 else 57) t ∧
      LoopArgs initial t i counts ∧ t.flags.df = s.flags.df ∧ trace.length ≤ 39 ∧ ∀ event ∈ trace, Granted g initial event := by
  obtain ⟨a, first, policyRun, atPolicy, argsA, dfA, n, grantA⟩ := test_lan_policy_granted entry cursor args
  cases limit : (policy initial).limitLAN with
  | true =>
    have done : Cursor initial 52 a := by simpa [limit] using atPolicy
    exact ⟨a, first, policyRun, by simpa [limit] using done, argsA, dfA, by omega, grantA⟩
  | false =>
    have at48 : Cursor initial 48 a := by simpa [limit] using atPolicy
    obtain ⟨t, second, lanRun, atLAN, argsT, dfT, bound, grantB⟩ := test_slot_lan_granted entry at48 listed argsA sameFamily
    refine ⟨t, _, policyRun.append lanRun, ?_, argsT, dfT.trans dfA, ?_, ?_⟩
    · cases isLAN : (slot initial i).endpoint.isLAN <;> simpa [limit, isLAN] using atLAN
    · simp only [List.length_append, n]
      omega
    · intro event member
      rcases List.mem_append.mp member with h | h
      · exact grantA event h
      · exact grantB event h

private theorem prefix_budget_grant {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (bits : s.regs.rdx.toNat = (policy initial).prefix (candidate initial)) :
    Discv5.Requirements.PrefixEqual.X86_64.retirementBudget (entered initial s .subnetPrefix) ≤ 176 := by
  change 10 * (s.regs.rdx.toNat / 8) + 9 + (if s.regs.rdx.toNat % 8 = 0 then 0 else 7) ≤ 176
  rw [bits]
  have fits := entry.prefixFits
  split <;> omega

theorem slot_matches_gate_granted {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 32 s) {i : Nat} {counts : Counts} (listed : i < slots)
    (args : LoopArgs initial s i counts) (direction : s.flags.df = false) :
    ∃ t trace, Replay initial.rip (returnPC initial) s trace t ∧
      Cursor initial (if slotMatches (policy initial) (candidate initial) initial.regs.rcx (slot initial i)
        then 52 else 57) t ∧ LoopArgs initial t i counts ∧ t.flags.df = false ∧ trace.length ≤ 228 ∧ ∀ event ∈ trace, Granted g initial event := by
  have decomposition : slotMatches (policy initial) (candidate initial) initial.regs.rcx (slot initial i) =
      (eligible initial i && prefixMatches initial i && ((policy initial).limitLAN || !(slot initial i).endpoint.isLAN)) := rfl
  obtain ⟨a, first, initialGate, atGate, argsA, dfA, n, grantA⟩ := slot_gate_granted entry cursor listed args
  cases eligibleSlot : eligible initial i with
  | false =>
    have done : Cursor initial 57 a := by simpa [eligibleSlot] using atGate
    refine ⟨a, first, initialGate, ?_, argsA, dfA.trans direction, by omega, grantA⟩
    simpa [decomposition, eligibleSlot] using done
  | true =>
    have at39 : Cursor initial 39 a := by simpa [eligibleSlot] using atGate
    have equalFamily : (slot initial i).endpoint.family = (candidate initial).family := by
      have all := eligibleSlot
      simp only [eligible, Bool.and_eq_true] at all
      exact beq_iff_eq.mp all.2
    obtain ⟨b, second, prepared, c42, argsB, left, right, bits, dfB, m, grantB⟩ :=
      prepare_prefix_call_granted entry at39 argsA
    have clear : b.flags.df = false := (dfB.trans dfA).trans direction
    have expected := prefix_child_result entry c42 listed left right bits
    have budget := prefix_budget_grant entry bits
    obtain ⟨c, third, called, c43, argsC, dfC, output, k, grantC⟩ := call_prefix_granted entry c42 listed argsB left right bits clear
    obtain ⟨d, fourth, tested, atPrefix, argsD, dfD, l, grantD⟩ :=
      test_prefix_result_granted entry c43 argsC (output.trans expected)
    cases matched : prefixMatches initial i with
    | false =>
      have done : Cursor initial 57 d := by simpa [matched] using atPrefix
      refine ⟨d, _, initialGate.append (prepared.append (called.append tested)), ?_, argsD,
        (dfD.trans (dfC.trans (dfB.trans dfA))).trans direction, ?_, ?_⟩
      · simpa [decomposition, eligibleSlot, matched] using done
      · simp only [List.length_append, m, k, l]
        omega
      · intro e seen
        simp only [List.mem_append] at seen
        rcases seen with h | h | h | h
        · exact grantA e h
        · exact grantB e h
        · exact grantC e h
        · exact grantD e h
    | true =>
      have at45 : Cursor initial 45 d := by simpa [matched] using atPrefix
      obtain ⟨t, fifth, lan, atLAN, argsT, dfT, h, grantE⟩ := slot_lan_gate_granted entry at45 listed argsD equalFamily
      refine ⟨t, _, initialGate.append (prepared.append (called.append (tested.append lan))), ?_, argsT,
        (dfT.trans (dfD.trans (dfC.trans (dfB.trans dfA)))).trans direction, ?_, ?_⟩
      · simpa [decomposition, eligibleSlot, matched] using atLAN
      · simp only [List.length_append, m, k, l]
        omega

      · intro e seen
        simp only [List.mem_append] at seen
        rcases seen with h | h | h | h | h
        · exact grantA e h
        · exact grantB e h
        · exact grantC e h
        · exact grantD e h
        · exact grantE e h

end Discv5.IPFits.X86_64
