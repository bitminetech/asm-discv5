import Proofs.Discv5IPFitsX86_64PublicLoop

namespace Discv5.IPFits.X86_64
open X86 Discv5.Baseline
open Discv5.IPLAN.X86_64 (sub_zf_q)
set_option maxRecDepth 6500
set_option maxHeartbeats 1800000

theorem candidateLAN_child_inputs {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 19 s) (argument : s.regs.rdi = candidateBase initial) :
    IPLAN.X86_64.inputFamily (entered initial s .candidateLAN) = (candidate initial).family ∧
    IPLAN.X86_64.inputAddress (entered initial s .candidateLAN) = (candidate initial).address := by
  let child := entered initial s .candidateLAN
  have input : child.regs.rdi = candidateBase initial := argument
  have endpointEq := candidate_endpoint entry (entry_read_frame (site := .candidateLAN) entry cursor)
  constructor
  · unfold IPLAN.X86_64.inputFamily
    rw [input]
    exact congrArg Endpoint.family endpointEq
  · unfold IPLAN.X86_64.inputAddress
    rw [input]
    change (⟨child.mem.readSize .q (candidateBase initial + 16#64),
      child.mem.readSize .q (candidateBase initial + 16#64 + 8#64)⟩ : IPLAN.AddressBytes) = _
    rw [BitVec.add_assoc]
    exact congrArg Endpoint.address endpointEq

theorem candidateLAN_child_entry {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 19 s) (argument : s.regs.rdi = candidateBase initial) :
    IPLAN.X86_64.Entry g.toGrants (entered initial s .candidateLAN) := by
  let child := entered initial s .candidateLAN
  have family := (candidateLAN_child_inputs entry cursor argument).1
  have input : child.regs.rdi = candidateBase initial := argument
  have region : IPLAN.X86_64.input child = candidateLoan initial := by
    unfold IPLAN.X86_64.input candidateLoan
    rw [input]
  have valid : (Region.mk s.regs.rdi 32).Valid := by
    change s.regs.rdi.toNat + 32 ≤ 2^64
    rw [argument]
    exact entry.candidateValid
  exact LANCall.entry (site := .candidateLAN) entry cursor rfl valid
    (family.symm ▸ entry.candidateFamily) (fun a seen => Or.inl (region ▸ seen))

theorem candidateLAN_child_public {ga gb : Grants} {a b sa sb : Cpu}
    (ea : Entry ga a) (eb : Entry gb b) (same : PublicEq a b)
    (ca : Cursor a 19 sa) (cb : Cursor b 19 sb)
    (argA : sa.regs.rdi = candidateBase a) (argB : sb.regs.rdi = candidateBase b) :
    IPLAN.X86_64.PublicEq (entered a sa .candidateLAN) (entered b sb .candidateLAN) := by
  obtain ⟨familyA, bytesA⟩ := candidateLAN_child_inputs ea ca argA
  obtain ⟨familyB, bytesB⟩ := candidateLAN_child_inputs eb cb argB
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change lanTarget a.rip = lanTarget b.rip
    rw [same.pc]
  · change sa.regs.rdi = sb.regs.rdi
    rw [argA, argB, same.candidateBase]
  · rw [familyA, familyB, same.candidate]
  · rw [bytesA, bytesB, same.candidate]
  · change (entered a sa .candidateLAN).regs.rsp = (entered b sb .candidateLAN).regs.rsp
    rw [entry_stack ca, entry_stack cb]
    simp [stack, same.sp]
  · change returnPC (entered a sa .candidateLAN) = returnPC (entered b sb .candidateLAN)
    rw [entry_return ca, entry_return cb, same.pc]

theorem candidateLAN_return_facts {g : Grants} {initial s t : Cpu}
    (entry : Entry g initial) (cursor : Cursor initial 19 s) (args : Arguments initial s)
    (mem : t.mem = (entered initial s .candidateLAN).mem) (live : t.ms = none)
    (pc : t.rip = IPLAN.X86_64.continuation (entered initial s .candidateLAN))
    (sp : t.regs.rsp = (entered initial s .candidateLAN).regs.rsp + 8#64)
    (kept : IPLAN.X86_64.kept t = IPLAN.X86_64.kept (entered initial s .candidateLAN)) :
    Cursor initial 20 t ∧ Arguments initial t ∧ t.flags.df = s.flags.df := by
  have at20 := returned_cursor (site := .candidateLAN) entry cursor mem live pc sp
  have scratch : t.mem.readSize .q (scratchWord initial 24) = s.mem.readSize .q (scratchWord initial 24) := by
    rw [mem]
    exact return_slot_keeps_scratch (site := .candidateLAN) entry cursor 24 (by simp)
  have rbx := congrArg (fun c : Cpu => c.regs.rbx) kept
  have rbp := congrArg (fun c : Cpu => c.regs.rbp) kept
  have r12 := congrArg (fun c : Cpu => c.regs.r12) kept
  have df := congrArg (fun c : Cpu => c.flags.df) kept
  exact ⟨at20, ⟨rbx.trans args.candidate, rbp.trans args.bucket, r12.trans args.exclude, scratch.trans args.state⟩, df⟩

theorem call_candidateLAN_paired {ga gb : Grants} {a b sa sb : Cpu}
    (ea : Entry ga a) (eb : Entry gb b) (same : PublicEq a b)
    (ca : Cursor a 19 sa) (cb : Cursor b 19 sb) (argsA : Arguments a sa) (argsB : Arguments b sb)
    (argA : sa.regs.rdi = candidateBase a) (argB : sb.regs.rdi = candidateBase b) :
    ∃ ta tb trace, Replay a.rip (returnPC a) sa trace ta ∧ Replay b.rip (returnPC b) sb trace tb ∧
      Cursor a 20 ta ∧ Cursor b 20 tb ∧ Arguments a ta ∧ Arguments b tb ∧
      ta.flags.df = sa.flags.df ∧ tb.flags.df = sb.flags.df ∧
      ta.regs.rax = IPLAN.reference (candidate a).family (candidate a).address ∧
      tb.regs.rax = IPLAN.reference (candidate b).family (candidate b).address := by
  let childA := entered a sa .candidateLAN
  let childB := entered b sb .candidateLAN
  obtain ⟨fA, bytesA⟩ := candidateLAN_child_inputs ea ca argA
  obtain ⟨fB, bytesB⟩ := candidateLAN_child_inputs eb cb argB
  have validA := candidateLAN_child_entry ea ca argA
  have validB := candidateLAN_child_entry eb cb argB
  have pub := candidateLAN_child_public ea eb same ca cb argA argB
  obtain ⟨ta, tb, trace, runA, runB, memA, memB, liveA, liveB, pcA, pcB, spA, spB,
    keptA, keptB, answerA, answerB⟩ :=
    LANCall.paired_runs X86_64.discv5_ip_lan.equal ea eb (firstA := childA) (firstB := childB)
      rfl rfl validA validB pub
  obtain ⟨ca20, argsTA, clearA⟩ := candidateLAN_return_facts ea ca argsA memA liveA pcA spA keptA
  obtain ⟨cb20, argsTB, clearB⟩ := candidateLAN_return_facts eb cb argsB memB liveB pcB spB keptB
  have sameCall : (⟨sitePC a.rip 19, 5, none, some ((stack a).base, 8)⟩ : Access) =
      ⟨sitePC b.rip 19, 5, none, some ((stack b).base, 8)⟩ := by simp [stack, same.pc, same.sp]
  refine ⟨ta, tb, ⟨sitePC a.rip 19, 5, none, some ((stack a).base, 8)⟩ :: trace,
    (entry_call ea .candidateLAN ca).append runA, ?_, ca20, cb20, argsTA, argsTB, clearA, clearB, ?_, ?_⟩
  · rw [sameCall]; exact (entry_call eb .candidateLAN cb).append runB
  · rw [answerA, fA, bytesA]
  · rw [answerB, fB, bytesB]

def candidatePolicyObservations (initial : Cpu) : List Access := limitedCandidateObservations initial

theorem candidate_policy_exact {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 16 s) (args : Arguments initial s) (state : s.regs.rax = stateBase initial) :
    ∃ t, Replay initial.rip (returnPC initial) s (candidatePolicyObservations initial) t ∧
      Cursor initial (if (policy initial).limitLAN then 22 else 18) t ∧ Arguments initial t ∧
      t.flags.df = s.flags.df := by
  let addr := stateBase initial + 0x828#64
  let a := (s.setFlags (Flags.sub .q (s.mem.readSize .q addr) 0 s.flags)).setRip (sitePC initial.rip 17)
  have effective : ({base := some .rax, disp := 0x828} : Ea).addr s (s.rip + 8#64) = addr := by
    change s.regs.rax + 0#64 + 0x828#64 = _
    rw [BitVec.add_zero, state]
  have compare : step (instructionAt 16) s = a := by
    have cmp := step_cmp_mem_imm (s := s) (len := 8) .q {base := some .rax, disp := 0x828} 0 cursor.live rfl
    rw [show instructionAt 16 = ⟨.bin .cmp .q (.mem {base := some .rax, disp := 0x828}) (.imm 0), 8⟩ from rfl, cmp]
    rw [effective, cursor.here, next_pc _ 16 17 8 (by decide)]
    rfl
  have read := cursor.retireAt entry compare
  have at17 : Cursor initial 17 a := cursor.keep rfl rfl rfl rfl
  have tested : Cc.ne.eval a.flags = (policy initial).limitLAN := by
    change (!(Flags.sub .q (s.mem.readSize .q addr) 0 s.flags).zf) = _
    rw [sub_zf_q]
    exact lan_word entry cursor.memory
  obtain ⟨branch, next⟩ := at17.branchAt (yes := 22) (no := 18) entry .ne 2 17
    (policy initial).limitLAN tested rfl rfl rfl
  have event : observe s (instructionAt 16) = ⟨sitePC initial.rip 16, 8, some (addr, 8), none⟩ := by
    change (⟨s.rip, 8, some (({base := some .rax, disp := 0x828} : Ea).addr s (s.rip + 8#64), 8), none⟩ : Access) = _
    rw [effective, cursor.here]
  rw [event] at read
  exact ⟨_, by simpa [candidatePolicyObservations, limitedCandidateObservations, addr] using read.append branch,
    next, ⟨args.candidate, args.bucket, args.exclude, args.state⟩, rfl⟩

def candidateResultObservations (initial : Cpu) : List Access :=
  [⟨sitePC initial.rip 20, 3, none, none⟩, ⟨sitePC initial.rip 21, 6, none, none⟩]

theorem candidate_result_exact {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 20 s) (args : Arguments initial s) (limit : (policy initial).limitLAN = false)
    (result : s.regs.rax = IPLAN.reference (candidate initial).family (candidate initial).address) :
    ∃ t, Replay initial.rip (returnPC initial) s (candidateResultObservations initial) t ∧
      Cursor initial (if bypassLAN initial then 72 else 22) t ∧ Arguments initial t ∧ t.flags.df = s.flags.df := by
  have answer : (s.regs.rax != 0) = bypassLAN initial := by
    rw [result]
    unfold bypassLAN Endpoint.isLAN
    rw [limit]
    unfold IPLAN.reference
    split <;> split <;> decide
  -- TEST changes flags and consumes only the oracle's undefined AF bit.
  let next := (s.undefBit.snd.setFlags
    (Flags.logic .q (s.regs.rax &&& s.regs.rax) s.undefBit.fst s.flags)).setRip (sitePC initial.rip 21)
  have ip : s.rip + 3#64 = sitePC initial.rip 21 := by
    rw [cursor.here]
    exact next_pc _ 20 21 3 (by decide)
  have effect : step (instructionAt 20) s = next := by
    rw [show instructionAt 20 = ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ from rfl,
      step_test_reg_reg .q .rax .rax cursor.live]
    have full (value : Val) : value &&& 18446744073709551615#64 = value := BitVec.and_allOnes
    simp [next, ip, Cpu.getReg, Cpu.undefBit, Oracle.draw, Cpu.setFlags, Cpu.setRip, Value.trunc, Size.mask,
      full, Regs.get]
  have testRun := cursor.retireAt entry effect
  have at21 : Cursor initial 21 next := cursor.keep rfl rfl rfl rfl
  have testedReturn : Cc.ne.eval next.flags = bypassLAN initial := by
    change (!(Flags.logic .q (s.regs.rax &&& s.regs.rax) _ _).zf) = _
    have full (value : Val) : value &&& (18446744073709551615 : Val) = value := BitVec.and_allOnes
    simp only [Flags.logic, Flags.fromResult, Value.isZero, Value.trunc, Size.mask, BitVec.and_self, full]
    exact answer
  obtain ⟨jump, atGate⟩ := at21.branchAt (yes := 72) (no := 22) entry .ne 6 210
    (bypassLAN initial) testedReturn rfl rfl rfl
  have ev : observe s (instructionAt 20) = ⟨sitePC initial.rip 20, 3, none, none⟩ := by
    change (⟨s.rip, 3, none, none⟩ : Access) = _
    rw [cursor.here]
  rw [ev] at testRun
  exact ⟨_, by simpa [candidateResultObservations] using testRun.append jump,
    atGate, ⟨args.candidate, args.bucket, args.exclude, args.state⟩, rfl⟩

theorem candidateLAN_paired {ga gb : Grants} {a b sa sb : Cpu}
    (ea : Entry ga a) (eb : Entry gb b) (same : PublicEq a b)
    (ca : Cursor a 16 sa) (cb : Cursor b 16 sb) (argsA : Arguments a sa) (argsB : Arguments b sb)
    (stateA : sa.regs.rax = stateBase a) (stateB : sb.regs.rax = stateBase b) :
    ∃ ta tb trace, Replay a.rip (returnPC a) sa trace ta ∧ Replay b.rip (returnPC b) sb trace tb ∧
      Cursor a (if bypassLAN a then 72 else 22) ta ∧ Cursor b (if bypassLAN b then 72 else 22) tb ∧
      Arguments a ta ∧ Arguments b tb ∧ ta.flags.df = sa.flags.df ∧ tb.flags.df = sb.flags.df := by
  obtain ⟨ua, policyA, gateA, argA, dfA⟩ := candidate_policy_exact ea ca argsA stateA
  obtain ⟨ub, policyB, gateB, argB, dfB⟩ := candidate_policy_exact eb cb argsB stateB
  have policyEq : candidatePolicyObservations a = candidatePolicyObservations b := by
    exact limitedCandidateObservations_public same
  cases limit : (policy a).limitLAN with
  | true =>
    have limitB : (policy b).limitLAN = true := by rw [← same.policy]; exact limit
    have atA : Cursor a 22 ua := by simpa [limit] using gateA
    have atB : Cursor b 22 ub := by simpa [limitB] using gateB
    have bypassA : bypassLAN a = false := by simp [bypassLAN, limit]
    have bypassB : bypassLAN b = false := by simp [bypassLAN, limitB]
    refine ⟨ua, ub, candidatePolicyObservations a, policyA, ?_, ?_, ?_, argA, argB, dfA, dfB⟩
    · rw [policyEq]; exact policyB
    · simpa [bypassA] using atA
    · simpa [bypassB] using atB
  | false =>
    have limitB : (policy b).limitLAN = false := by rw [← same.policy]; exact limit
    have atA : Cursor a 18 ua := by simpa [limit] using gateA
    have atB : Cursor b 18 ub := by simpa [limitB] using gateB
    obtain ⟨moveA, ca19⟩ := atA.moveReg (j := 19) ea .rdi .rbx 3 (by decide) rfl rfl
    obtain ⟨moveB, cb19⟩ := atB.moveReg (j := 19) eb .rdi .rbx 3 (by decide) rfl rfl
    let va := moveValue ua .rdi ua.regs.rbx (sitePC a.rip 19)
    let vb := moveValue ub .rdi ub.regs.rbx (sitePC b.rip 19)
    have argumentA : va.regs.rdi = candidateBase a := argA.candidate
    have argumentB : vb.regs.rdi = candidateBase b := argB.candidate
    have argsVA : Arguments a va := ⟨argA.candidate, argA.bucket, argA.exclude, argA.state⟩
    have argsVB : Arguments b vb := ⟨argB.candidate, argB.bucket, argB.exclude, argB.state⟩
    obtain ⟨wa, wb, callTrace, callA, callB, ca20, cb20, argWA, argWB, clearA, clearB, ansA, ansB⟩ :=
      call_candidateLAN_paired ea eb same ca19 cb19 argsVA argsVB argumentA argumentB
    obtain ⟨ta, testA, nextA, argsTA, dfTA⟩ := candidate_result_exact ea ca20 argWA limit ansA
    obtain ⟨tb, testB, nextB, argsTB, dfTB⟩ := candidate_result_exact eb cb20 argWB limitB ansB
    have sameMove : (⟨sitePC a.rip 18, 3, none, none⟩ : Access) = ⟨sitePC b.rip 18, 3, none, none⟩ := by rw [same.pc]
    have sameTest : candidateResultObservations a = candidateResultObservations b := by simp [candidateResultObservations, same.pc]
    refine ⟨ta, tb, ((candidatePolicyObservations a ++ [⟨sitePC a.rip 18, 3, none, none⟩]) ++ callTrace) ++ candidateResultObservations a,
      ((policyA.append moveA).append callA).append testA, ?_, nextA, nextB, argsTA, argsTB,
      dfTA.trans (clearA.trans dfA), dfTB.trans (clearB.trans dfB)⟩
    rw [policyEq, sameMove, sameTest]
    exact ((policyB.append moveB).append callB).append testB

end Discv5.IPFits.X86_64
