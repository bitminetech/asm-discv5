import Proofs.Discv5IPFitsX86_64CountGrants
import Proofs.Discv5IPFitsX86_64PrefixGrants
import Proofs.Discv5IPFitsX86_64Prefix

namespace Discv5.IPFits.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 6500
set_option maxHeartbeats 1800000

theorem prepare_prefix_call_granted {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 39 s) {i : Nat} {counts : Counts} (args : LoopArgs initial s i counts) :
    ∃ t trace, Replay initial.rip (returnPC initial) s trace t ∧ Cursor initial 42 t ∧
      LoopArgs initial t i counts ∧ t.regs.rdi = slotBase initial i + 0x58#64 ∧
      t.regs.rsi = candidateBase initial + 0x10#64 ∧
      t.regs.rdx.toNat = (policy initial).prefix (candidate initial) ∧
      t.flags.df = s.flags.df ∧ trace.length = 3 ∧ ∀ event ∈ trace, Granted g initial event := by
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
  refine ⟨_, _, first.append (second.append third), c42, args.preserve rfl rfl rfl rfl rfl rfl,
    ?_, ?_, args.prefixBits, rfl, rfl, ?_⟩
  · exact congrArg (fun x : Val => x + 0x58#64) args.pointer
  · exact congrArg (fun x : Val => x + 0x10#64) args.args.candidate

  · have firstGrant : Granted g initial ⟨sitePC initial.rip 39, 4, none, none⟩ := no_data_grant entry 39
    have secondGrant : Granted g initial ⟨sitePC initial.rip 40, 4, none, none⟩ := no_data_grant entry 40
    have thirdGrant : Granted g initial ⟨sitePC initial.rip 41, 5, some (scratchWord initial 16, 8), none⟩ := by
      refine ⟨caller_code_grant entry 41, ?_, ?_⟩
      · intro p width same
        simp only [Option.some.injEq, Prod.mk.injEq] at same
        obtain ⟨rfl, rfl⟩ := same.symm
        apply read_grant entry
        right; right; right; right; left
        intro j fit
        exact workInside (workWord (off := 16) entry (by decide) j fit)
      · simp
    intro event member
    simp only [List.mem_append, List.mem_singleton] at member
    rcases member with h | h | h
    · exact h ▸ firstGrant
    · exact h ▸ secondGrant
    · exact h ▸ thirdGrant


theorem prefix_child_covered {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 42 s) {i : Nat} (listed : i < slots)
    (left : s.regs.rdi = slotBase initial i + 0x58#64)
    (right : s.regs.rsi = candidateBase initial + 0x10#64)
    (bits : s.regs.rdx.toNat = (policy initial).prefix (candidate initial)) :
    (∀ p, (Discv5.Requirements.PrefixEqual.X86_64.leftExtent (entered initial s .subnetPrefix)).Contains p →
      (tableLoan initial).Contains p) ∧
    (∀ p, (Discv5.Requirements.PrefixEqual.X86_64.rightExtent (entered initial s .subnetPrefix)).Contains p →
      (candidateLoan initial).Contains p) ∧
    (∀ p, (Discv5.Requirements.PrefixEqual.X86_64.stackExtent (entered initial s .subnetPrefix)).Contains p →
      (stack initial).Contains p) := by
  let child := entered initial s .subnetPrefix
  have count : Discv5.Requirements.PrefixEqual.X86_64.count child ≤ 16 := by
    change Discv5.Reference.prefixBytes s.regs.rdx.toNat ≤ 16
    rw [bits]
    exact prefixBytes_within _ entry.prefixFits
  have table := table_valid entry
  change (tableBase initial).toNat + slots * stride ≤ 2^64 at table
  have offset : i * stride + 88 + 16 ≤ slots * stride := by
    simp only [slots, stride] at *
    omega
  have start := slot_point_nat entry (off := 88) listed (by decide)
  have rightStart : (candidateBase initial + 0x10#64).toNat = (candidateBase initial).toNat + 16 := by
    rw [BitVec.toNat_add_of_lt (show (candidateBase initial).toNat + (0x10#64).toNat < 2^64 by
      change (candidateBase initial).toNat + 16 < 2^64
      have := entry.candidateValid
      omega)]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · intro a found
    change s.regs.rdi.toNat ≤ a.toNat ∧
      a.toNat < s.regs.rdi.toNat + Discv5.Requirements.PrefixEqual.X86_64.count child at found
    rw [left] at found
    change (tableBase initial).toNat ≤ a.toNat ∧ a.toNat < (tableBase initial).toNat + slots * stride
    rw [start] at found
    omega
  · intro a found
    change s.regs.rsi.toNat ≤ a.toNat ∧
      a.toNat < s.regs.rsi.toNat + Discv5.Requirements.PrefixEqual.X86_64.count child at found
    rw [right] at found
    change (candidateBase initial + 8#64).toNat ≤ a.toNat ∧ a.toNat < (candidateBase initial + 8#64).toNat + 24
    have candidateStart : (candidateBase initial + 8#64).toNat = (candidateBase initial).toNat + 8 := by
      rw [BitVec.toNat_add_of_lt (show (candidateBase initial).toNat + (8#64).toNat < 2^64 by
        change (candidateBase initial).toNat + 8 < 2^64
        have := entry.candidateValid
        omega)]
      rfl
    rw [rightStart] at found
    rw [candidateStart]
    omega
  · intro a found
    change (IPLAN.X86_64.stack (entered initial s .subnetPrefix)).Contains a at found
    exact child_stack_covered cursor a found


theorem prefix_observations_length (s : Cpu) (sites : List (Fin 24)) :
    (PrefixCall.observations s sites).length = sites.length := by
  induction sites generalizing s with
  | nil => rfl
  | cons site sites ih => simp [PrefixCall.observations, ih]

theorem call_prefix_granted {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 42 s) {i : Nat} {counts : Counts} (listed : i < slots)
    (args : LoopArgs initial s i counts)
    (left : s.regs.rdi = slotBase initial i + 0x58#64)
    (right : s.regs.rsi = candidateBase initial + 0x10#64)
    (bits : s.regs.rdx.toNat = (policy initial).prefix (candidate initial))
    (direction : s.flags.df = false) :
    ∃ t trace, Replay initial.rip (returnPC initial) s trace t ∧ Cursor initial 43 t ∧
      LoopArgs initial t i counts ∧ t.flags.df = s.flags.df ∧
      t.regs.rax = Discv5.Requirements.PrefixEqual.X86_64.referenceResult (entered initial s .subnetPrefix) ∧
      trace.length = 1 + Discv5.Requirements.PrefixEqual.X86_64.retirementBudget (entered initial s .subnetPrefix) ∧
      ∀ event ∈ trace, Granted g initial event := by
  let first := entered initial s .subnetPrefix
  have child := prefix_child_entry entry cursor listed left right bits direction
  obtain ⟨t, trace, run, next, argsT, df, result, length⟩ := call_prefix entry cursor args child
  obtain ⟨leftLoan, rightLoan, savedLoan⟩ := prefix_child_covered entry cursor listed left right bits
  obtain ⟨u, sites, childRun, budget, _, _, _, _, _, _, _, granted⟩ :=
    PrefixCall.run_granted X86_64.discv5_prefix_equal.equal entry (first := first) rfl child rfl
      leftLoan rightLoan savedLoan
  have candidate := (entry_call entry .subnetPrefix cursor).append childRun
  have traceEq := (run.same_length candidate (by
    simpa [prefix_observations_length, budget, Nat.add_comm] using length)).2
  refine ⟨t, trace, run, next, argsT, df, result, length, ?_⟩
  rw [traceEq]
  intro event member
  simp only [List.mem_append, List.mem_singleton] at member
  rcases member with h | h
  · exact h ▸ call_event_grant entry .subnetPrefix
  · exact granted event h

theorem test_prefix_result_granted {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 43 s) {i : Nat} {counts : Counts} (args : LoopArgs initial s i counts)
    (answer : s.regs.rax = Discv5.Reference.prefixEqual (slot initial i).endpoint.byte
      (candidate initial).byte ((policy initial).prefix (candidate initial))) :
    ∃ t trace, Replay initial.rip (returnPC initial) s trace t ∧
      Cursor initial (if prefixMatches initial i then 45 else 57) t ∧
      LoopArgs initial t i counts ∧ t.flags.df = s.flags.df ∧ trace.length = 2 ∧ ∀ event ∈ trace, Granted g initial event := by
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
  have candidate := ran.append jump
  have traceEq := (run.same_length candidate (by simpa using length)).2
  refine ⟨t, trace, run, next, argsT, df, length, ?_⟩
  rw [traceEq]
  have firstGrant : Granted g initial (observe s (instructionAt 43)) := by
    change Granted g initial ⟨s.rip, 3, none, none⟩
    rw [cursor.here]
    exact no_data_grant entry 43
  intro event member
  simp only [List.mem_append, List.mem_singleton] at member
  rcases member with h | h
  · exact h ▸ firstGrant
  · exact h ▸ no_data_grant entry 44

end Discv5.IPFits.X86_64
