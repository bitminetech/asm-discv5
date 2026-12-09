import Proofs.Discv5IPFitsX86_64Slot
import Proofs.Discv5IPFitsReference
import Equal.Discv5IPLANX86_64
import Equal.Discv5PrefixEqualX86_64

namespace Discv5.IPFits.X86_64

open X86
open Discv5.Baseline

set_option maxRecDepth 5000
set_option maxHeartbeats 1000000

theorem Cursor.leaReg {g : Grants} {initial s : Cpu} {i j : Site}
    (entry : Entry g initial) (cursor : Cursor initial i s) (dst src : GPR) (disp : Val) (len : Nat)
    (notStack : dst ≠ .rsp)
    (instruction : instructionAt i = ⟨.lea .q dst {base := some src, disp := disp}, len⟩)
    (delta : offsets[i.val]! + len = offsets[j.val]!) :
    let t := moveValue s dst (s.regs.get src + disp) (sitePC initial.rip j)
    Replay initial.rip (returnPC initial) s [⟨sitePC initial.rip i, len, none, none⟩] t ∧
      Cursor initial j t := by
  let t := moveValue s dst (s.regs.get src + disp) (sitePC initial.rip j)
  have offset : ({base := some src, disp := disp} : Ea).offset s (s.rip + BitVec.ofNat 64 len) =
      s.regs.get src + disp := by simp [Ea.offset]
  have effect : step (instructionAt i) s = t := by
    rw [instruction, step_lea .q dst _ cursor.live rfl, offset, cursor.here, next_pc _ _ _ _ delta]
    simp [t, moveValue, Cpu.setReg, Cpu.setRip, Value.writeView_q]
  have ran := cursor.retireAt entry effect
  rw [instruction] at ran
  change Replay initial.rip (returnPC initial) s [⟨s.rip, len, none, none⟩] t at ran
  rw [cursor.here] at ran
  have sp : t.regs.rsp = s.regs.rsp := by
    change (s.regs.set dst _).rsp = _
    cases dst <;> first | rfl | contradiction
  exact ⟨ran, cursor.keep rfl rfl sp rfl⟩

theorem prepare_prefix_call {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 39 s) {i : Nat} {counts : Counts} (args : LoopArgs initial s i counts) :
    ∃ t trace, Replay initial.rip (returnPC initial) s trace t ∧ Cursor initial 42 t ∧
      LoopArgs initial t i counts ∧ t.regs.rdi = slotBase initial i + 0x58#64 ∧
      t.regs.rsi = candidateBase initial + 0x10#64 ∧
      t.regs.rdx.toNat = (policy initial).prefix (candidate initial) ∧
      t.flags.df = s.flags.df ∧ trace.length = 3 := by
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
    ?_, ?_, args.prefixBits, rfl, rfl⟩
  · exact congrArg (fun x : Val => x + 0x58#64) args.pointer
  · exact congrArg (fun x : Val => x + 0x10#64) args.args.candidate

theorem slot_point_nat {g : Grants} {initial : Cpu} (entry : Entry g initial)
    {i off : Nat} (listed : i < slots) (fit : off < stride) :
    (slotBase initial i + BitVec.ofNat 64 off).toNat = (tableBase initial).toNat + i * stride + off := by
  have valid := table_valid entry
  change (tableBase initial).toNat + slots * stride ≤ 2^64 at valid
  have within : i * stride + off < slots * stride := by
    simp only [slots, stride] at *
    omega
  change ((tableBase initial + BitVec.ofNat 64 (i * stride)) + BitVec.ofNat 64 off).toNat = _
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show i * stride + off < 2^64 by omega),
    Nat.mod_eq_of_lt (show (tableBase initial).toNat + (i * stride + off) < 2^64 by omega)]
  omega

theorem prefix_child_entry {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 42 s) {i : Nat} (listed : i < slots)
    (left : s.regs.rdi = slotBase initial i + 0x58#64)
    (right : s.regs.rsi = candidateBase initial + 0x10#64)
    (bits : s.regs.rdx.toNat = (policy initial).prefix (candidate initial))
    (direction : s.flags.df = false) :
    Discv5.Requirements.PrefixEqual.X86_64.Entry (prefixAuthority g) (entered initial s .subnetPrefix) := by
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
  have leftValid : (Discv5.Requirements.PrefixEqual.X86_64.leftExtent child).Valid := by
    change (s.regs.rdi).toNat + Discv5.Requirements.PrefixEqual.X86_64.count child ≤ 2^64
    rw [left, start]
    omega
  have rightStart : (candidateBase initial + 0x10#64).toNat = (candidateBase initial).toNat + 16 := by
    rw [BitVec.toNat_add_of_lt (show (candidateBase initial).toNat + (0x10#64).toNat < 2^64 by
      change (candidateBase initial).toNat + 16 < 2^64
      have := entry.candidateValid
      omega)]
    rfl
  have rightValid : (Discv5.Requirements.PrefixEqual.X86_64.rightExtent child).Valid := by
    change (s.regs.rsi).toNat + Discv5.Requirements.PrefixEqual.X86_64.count child ≤ 2^64
    rw [right, rightStart]
    have := entry.candidateValid
    omega
  apply PrefixCall.entry entry cursor leftValid rightValid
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
  · exact direction

private theorem read_word_byte (m : Mem) (base : Val) (i : Nat) (fit : i < 8) :
    (m.readSize .q base).extractLsb' (i * 8) 8 = m.read (base + BitVec.ofNat 64 i) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j bound
  rw [BitVec.getLsbD_extractLsb', show m.readSize .q base = m.readN base 8 from rfl]
  have same := Discv5.Bucket.X86_64.readN_bit m base 8 i j fit bound (by omega)
  simpa [Nat.mul_comm, bound] using same

theorem endpoint_byte (m : Mem) (p : Val) (i : Nat) (fit : i < 16) :
    (endpoint m p).byte i = m.read (p + 16#64 + BitVec.ofNat 64 i) := by
  by_cases lower : i < 8
  · simp only [Endpoint.byte, endpoint, IPLAN.X86_64.endpointAddress, if_pos lower]
    exact read_word_byte m (p + 16#64) i lower
  · simp only [Endpoint.byte, endpoint, IPLAN.X86_64.endpointAddress, if_neg lower]
    rw [read_word_byte _ _ _ (by omega)]
    congr 1
    change p + 24#64 + BitVec.ofNat 64 (i - 8) = p + 16#64 + BitVec.ofNat 64 i
    have delta : 8 + (i - 8) = i := by omega
    have shift : p + 24#64 = p + 16#64 + BitVec.ofNat 64 8 := by rw [BitVec.add_assoc]; rfl
    rw [shift, BitVec.add_assoc (p + 16#64), ← BitVec.ofNat_add, delta]

theorem prefix_child_result {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 42 s) {i : Nat} (listed : i < slots)
    (left : s.regs.rdi = slotBase initial i + 0x58#64)
    (right : s.regs.rsi = candidateBase initial + 0x10#64)
    (bits : s.regs.rdx.toNat = (policy initial).prefix (candidate initial)) :
    Discv5.Requirements.PrefixEqual.X86_64.referenceResult (entered initial s .subnetPrefix) =
      Discv5.Reference.prefixEqual (slot initial i).endpoint.byte (candidate initial).byte
        ((policy initial).prefix (candidate initial)) := by
  let child := entered initial s .subnetPrefix
  have stable := entry_read_frame (site := .subnetPrefix) entry cursor
  change Discv5.Reference.prefixEqual
    (fun j => child.mem.read (s.regs.rdi + BitVec.ofNat 64 j))
    (fun j => child.mem.read (s.regs.rsi + BitVec.ofNat 64 j)) s.regs.rdx.toNat = _
  rw [left, right, bits]
  have bound := prefixBytes_within _ entry.prefixFits
  apply prefix_agrees
  · intro j within
    have fit : j < 16 := by omega
    rw [slot, endpoint_byte _ _ _ fit]
    change child.mem.read (slotBase initial i + 0x58#64 + BitVec.ofNat 64 j) =
      initial.mem.read (slotBase initial i + 0x48#64 + 16#64 + BitVec.ofNat 64 j)
    have shift : slotBase initial i + 0x48#64 + 16#64 = slotBase initial i + 0x58#64 := by
      rw [BitVec.add_assoc]
      rfl
    rw [shift]
    change child.mem.read (slotBase initial i + 0x58#64 + BitVec.ofNat 64 j) = _
    change child.mem.read (slotBase initial i + BitVec.ofNat 64 88 + BitVec.ofNat 64 j) = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact slot_byte entry stable listed (by change 88 + j < 448; omega)
  · intro j within
    have fit : j < 16 := by omega
    rw [candidate, endpoint_byte _ _ _ fit]
    apply stable
    apply entry.distinctStack (candidateLoan initial) (by simp [codeLoans, inputLoans])
    have member := Discv5.Bucket.X86_64.offset_in (candidate_valid entry) (show 8 + j < 24 by omega)
    change (candidateLoan initial).Contains (candidateBase initial + 8#64 + BitVec.ofNat 64 (8 + j)) at member
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_assoc (candidateBase initial) 8#64 8#64] at member
    exact member

theorem first_prefix_entry {g : Grants} {initial : Cpu} (entry : Entry g initial)
    (enabled : limitsDisabled initial = false) (notBypassed : bypassLAN initial = false)
    (firstEligible : eligible initial 0 = true) :
    ∃ s trace, Replay initial.rip (returnPC initial) initial trace s ∧ Cursor initial 42 s ∧
      LoopArgs initial s 0 (0, 0) ∧
      Discv5.Requirements.PrefixEqual.X86_64.Entry (prefixAuthority g) (entered initial s .subnetPrefix) ∧
      trace.length ≤ 74 := by
  obtain ⟨a, first, setup, c13, argsA, state, dfA, n⟩ := prepare entry
  obtain ⟨b, second, limits, atLimits, argsB, stateB, dfB, m⟩ := limits_guard entry c13 argsA state
  have c16 : Cursor initial 16 b := by simpa [enabled] using atLimits
  obtain ⟨c, third, lan, atCandidate, argsC, dfC, k⟩ :=
    candidate_lan X86_64.discv5_ip_lan.equal entry c16 argsB stateB
  have c22 : Cursor initial 22 c := by simpa [notBypassed] using atCandidate
  obtain ⟨d, fourth, scan, c32, start, dfD, l⟩ := begin_scan entry c22 argsC
  obtain ⟨e, fifth, gate, atGate, argsE, dfE, j⟩ := slot_gate entry c32 (i := 0) (by decide) start.loop
  have c39 : Cursor initial 39 e := by simpa [firstEligible] using atGate
  obtain ⟨f, sixth, argsRun, c42, argsF, left, right, bits, dfF, h⟩ := prepare_prefix_call entry c39 argsE
  have direction : f.flags.df = false := by
    rw [dfF, dfE, dfD, dfC, dfB, dfA, entry.directionClear]
  have child := prefix_child_entry entry c42 (i := 0) (by decide) left right bits direction
  refine ⟨f, _, setup.append (limits.append (lan.append (scan.append (gate.append argsRun)))), c42,
    argsF, child, ?_⟩
  simp only [List.length_append, n, m, h]
  omega

private theorem observations_length (first : Cpu) (sites : List (Fin 24)) :
    (PrefixCall.observations first sites).length = sites.length := by
  induction sites generalizing first with
  | nil => rfl
  | cons _ _ ih => simp [PrefixCall.observations, ih]

theorem return_slot_keeps_scratch {g : Grants} {initial s : Cpu} {site : CallSite} (entry : Entry g initial)
    (cursor : Cursor initial site.site s) (off : Nat) (allowed : off = 0 ∨ off = 8 ∨ off = 16 ∨ off = 24) :
    (entered initial s site).mem.readSize .q (scratchWord initial (BitVec.ofNat 64 off)) =
      s.mem.readSize .q (scratchWord initial (BitVec.ofNat 64 off)) := by
  rw [entry_memory cursor]
  apply Discv5.Bucket.X86_64.read_word_unchanged
  intro k hk
  apply Discv5.Bucket.X86_64.writeN_outside
  intro i hi impossible
  change i < 8 at hi
  have ks : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  have is : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases allowed with rfl | rfl | rfl | rfl <;>
    rcases ks with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases is with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [scratchWord, stack] at impossible <;> bv_decide

theorem call_prefix {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 42 s) {i : Nat} {counts : Counts} (args : LoopArgs initial s i counts)
    (child : Discv5.Requirements.PrefixEqual.X86_64.Entry (prefixAuthority g) (entered initial s .subnetPrefix)) :
    ∃ t trace, Replay initial.rip (returnPC initial) s trace t ∧ Cursor initial 43 t ∧
      LoopArgs initial t i counts ∧ t.flags.df = s.flags.df ∧
      t.regs.rax = Discv5.Requirements.PrefixEqual.X86_64.referenceResult (entered initial s .subnetPrefix) ∧
      trace.length = 1 + Discv5.Requirements.PrefixEqual.X86_64.retirementBudget (entered initial s .subnetPrefix) := by
  let first := entered initial s .subnetPrefix
  have enteredRun := entry_call entry .subnetPrefix cursor
  obtain ⟨t, sites, run, budget, answer, mem, live, pc, sp, saved, machine⟩ :=
    PrefixCall.run X86_64.discv5_prefix_equal.equal entry (first := first) rfl child
  have c43 := returned_cursor (site := .subnetPrefix) entry cursor mem live pc sp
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
  have direction : t.flags.df = s.flags.df := machine.2.1
  refine ⟨t, _, enteredRun.append run, c43, argsT, direction, answer, ?_⟩
  simp [observations_length, budget, Nat.add_comm]
  rfl

def prefixMatches (initial : Cpu) (i : Nat) : Bool :=
  Discv5.Reference.prefixEqual (slot initial i).endpoint.byte (candidate initial).byte
    ((policy initial).prefix (candidate initial)) == 1

theorem test_prefix_result {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 43 s) {i : Nat} {counts : Counts} (args : LoopArgs initial s i counts)
    (answer : s.regs.rax = Discv5.Reference.prefixEqual (slot initial i).endpoint.byte
      (candidate initial).byte ((policy initial).prefix (candidate initial))) :
    ∃ t trace, Replay initial.rip (returnPC initial) s trace t ∧
      Cursor initial (if prefixMatches initial i then 45 else 57) t ∧
      LoopArgs initial t i counts ∧ t.flags.df = s.flags.df ∧ trace.length = 2 := by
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
  have truth : (s.regs.rax != 0) = prefixMatches initial i := by
    rw [answer]
    unfold prefixMatches Discv5.Reference.prefixEqual
    split <;> decide
  have decision : Cc.e.eval tested.flags = !(prefixMatches initial i) := by
    change (Flags.logic .q (s.regs.rax &&& s.regs.rax) _ _).zf = _
    have full (value : Val) : value &&& (18446744073709551615 : Val) = value := BitVec.and_allOnes
    simp only [Flags.logic, Flags.fromResult, Value.isZero, Value.trunc, Size.mask, BitVec.and_self, full]
    simpa only [bne, Bool.not_not] using congrArg Bool.not truth
  obtain ⟨jump, next⟩ := c44.branchAt (yes := 57) (no := 45) entry .e 2 48
    (!(prefixMatches initial i)) decision rfl rfl rfl
  have next' : Cursor initial (if prefixMatches initial i then 45 else 57)
      (tested.setRip (sitePC initial.rip (if !(prefixMatches initial i) then 57 else 45))) := by
    cases h : prefixMatches initial i <;> simpa [h] using next
  exact ⟨_, _, ran.append jump, next', args.preserve rfl rfl rfl rfl rfl rfl, rfl, by simp⟩

end Discv5.IPFits.X86_64
