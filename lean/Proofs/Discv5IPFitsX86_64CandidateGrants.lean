import Proofs.Discv5IPFitsX86_64LANGrants
import Proofs.Discv5IPFitsX86_64Candidate

namespace Discv5.IPFits.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in read_word_unchanged)
open Discv5.IPLAN.X86_64 (sub_zf_q)
set_option maxRecDepth 6500
set_option maxHeartbeats 1800000

theorem candidate_lan_trace_granted {g : Grants} {initial s : Cpu} (callee : LANCall.Checked) (entry : Entry g initial)
    (cursor : Cursor initial 16 s) (args : Arguments initial s) (state : s.regs.rax = stateBase initial) :
    ∃ t trace, Replay initial.rip (returnPC initial) s trace t ∧
      Cursor initial (if bypassLAN initial then 72 else 22) t ∧ Arguments initial t ∧
      t.flags.df = s.flags.df ∧ trace.length ≤ 38 ∧ ∀ event ∈ trace, Granted g initial event := by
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
  have cmpGrant : Granted g initial (observe s (instructionAt 16)) := by
    change Granted g initial ⟨s.rip, 8, some (({base := some .rax, disp := 0x828} : Ea).addr s (s.rip + 8#64), 8), none⟩
    rw [effective, cursor.here]
    refine ⟨caller_code_grant entry 16, ?_, ?_⟩
    · intro p width same
      simp only [Option.some.injEq, Prod.mk.injEq] at same
      obtain ⟨rfl, rfl⟩ := same.symm
      apply read_grant entry
      right; right; left
      intro j fit
      have position : addr + BitVec.ofNat 64 j = (policyLoan initial).base + BitVec.ofNat 64 (32+j) := by
        change stateBase initial + 0x828#64 + BitVec.ofNat 64 j =
          (stateBase initial + 0x808#64) + BitVec.ofNat 64 (32+j)
        bv_omega
      rw [position]
      exact offset_in (policy_valid entry) (by change 32 + j < 40; omega)
    · simp
  cases limit : (policy initial).limitLAN with
  | true =>
    obtain ⟨branch, next⟩ := at17.branchAt (yes := 22) (no := 18) entry .ne 2 17 true
      (tested.trans limit) rfl rfl rfl
    have config : bypassLAN initial = false := by simp [bypassLAN, limit]
    rw [config]
    refine ⟨_, _, read.append branch, next, ⟨args.candidate, args.bucket, args.exclude, args.state⟩,
      rfl, by change 2 ≤ 38; decide, ?_⟩
    intro event member
    simp only [List.mem_append, List.mem_singleton] at member
    rcases member with h | h
    · exact h ▸ cmpGrant
    · exact h ▸ no_data_grant entry 17
  | false =>
    obtain ⟨branch, at18⟩ := at17.branchAt (yes := 22) (no := 18) entry .ne 2 17 false
      (tested.trans limit) rfl rfl rfl
    obtain ⟨argument, at19⟩ := at18.moveReg (j := 19) entry .rdi .rbx 3 (by decide) rfl rfl
    let before := moveValue (a.setRip (sitePC initial.rip 18)) .rdi a.regs.rbx (sitePC initial.rip 19)
    let child := entered initial before .candidateLAN
    have atCall : Cursor initial 19 before := at19
    have native := entry_call entry .candidateLAN atCall
    have input : child.regs.rdi = candidateBase initial := args.candidate
    have endpointEq := candidate_endpoint entry (entry_read_frame (site := .candidateLAN) entry atCall)
    have family : IPLAN.X86_64.inputFamily child = (candidate initial).family := by
      unfold IPLAN.X86_64.inputFamily
      rw [input]
      exact congrArg Endpoint.family endpointEq
    have bytes : IPLAN.X86_64.inputAddress child = (candidate initial).address := by
      unfold IPLAN.X86_64.inputAddress
      rw [input]
      change (⟨child.mem.readSize .q (candidateBase initial + 16#64),
          child.mem.readSize .q (candidateBase initial + 16#64 + 8#64)⟩ : IPLAN.AddressBytes) = _
      rw [BitVec.add_assoc]
      exact congrArg Endpoint.address endpointEq
    have region : IPLAN.X86_64.input child = candidateLoan initial := by
      unfold IPLAN.X86_64.input candidateLoan
      rw [input]
    have valid : (Region.mk before.regs.rdi 32).Valid := by
      change before.regs.rdi.toNat + 32 ≤ 2^64
      change child.regs.rdi = _ at input
      rw [show before.regs.rdi = child.regs.rdi from rfl, input]
      exact entry.candidateValid
    have childEntry := LANCall.entry (site := .candidateLAN) entry atCall rfl valid
      (family.symm ▸ entry.candidateFamily) (fun a seen => Or.inl (region ▸ seen))
    obtain ⟨u, childTrace, childRun, bound, mem, live, pc, sp, kept, boolean, childGranted⟩ :=
      LANCall.run_granted callee entry (first := child) rfl childEntry
        (fun p seen => Or.inl (region ▸ seen)) (child_stack_covered atCall)
    have at20 := returned_cursor (site := .candidateLAN) entry atCall mem live pc sp
    have childArgs : Arguments initial child := by
      refine ⟨args.candidate, args.bucket, args.exclude, ?_⟩
      rw [entry_memory (site := .candidateLAN) atCall]
      change (((before.mem).writeSize .q (stack initial).base (sitePC initial.rip 20)).readSize .q
        (scratchWord initial 24)) = stateBase initial
      rw [← args.state]
      apply read_word_unchanged
      intro k hk
      apply Discv5.Bucket.X86_64.writeN_outside
      intro i hi impossible
      change i < 8 at hi
      have ks : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
      have is : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
      rcases ks with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases is with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [scratchWord, stack] at impossible <;> bv_decide
    have argsU := retained childArgs kept
    have output : u.regs.rax = IPLAN.reference (candidate initial).family (candidate initial).address := by
      rw [boolean, family, bytes]
    have answer : (u.regs.rax != 0) = bypassLAN initial := by
      rw [output]
      unfold bypassLAN Endpoint.isLAN
      rw [limit]
      unfold IPLAN.reference
      split <;> split <;> decide
    -- TEST changes flags and consumes only the oracle's undefined AF bit.
    let next := (u.undefBit.snd.setFlags
      (Flags.logic .q (u.regs.rax &&& u.regs.rax) u.undefBit.fst u.flags)).setRip (sitePC initial.rip 21)
    have ip : u.rip + 3#64 = sitePC initial.rip 21 := by
      rw [at20.here]
      exact next_pc _ 20 21 3 (by decide)
    have effect : step (instructionAt 20) u = next := by
      rw [show instructionAt 20 = ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ from rfl,
        step_test_reg_reg .q .rax .rax at20.live]
      have full (value : Val) : value &&& 18446744073709551615#64 = value := BitVec.and_allOnes
      simp [next, ip, Cpu.getReg, Cpu.undefBit, Oracle.draw, Cpu.setFlags, Cpu.setRip, Value.trunc, Size.mask,
        full, Regs.get]
    have testRun := at20.retireAt entry effect
    have at21 : Cursor initial 21 next := at20.keep rfl rfl rfl rfl
    have testedReturn : Cc.ne.eval next.flags = bypassLAN initial := by
      change (!(Flags.logic .q (u.regs.rax &&& u.regs.rax) _ _).zf) = _
      have full (value : Val) : value &&& (18446744073709551615 : Val) = value := BitVec.and_allOnes
      simp only [Flags.logic, Flags.fromResult, Value.isZero, Value.trunc, Size.mask, BitVec.and_self, full]
      exact answer
    obtain ⟨jump, atGate⟩ := at21.branchAt (yes := 72) (no := 22) entry .ne 6 210
      (bypassLAN initial) testedReturn rfl rfl rfl
    refine ⟨_, _, read.append (branch.append (argument.append (native.append (childRun.append (testRun.append jump))))),
      atGate, ⟨argsU.candidate, argsU.bucket, argsU.exclude, argsU.state⟩, ?_, ?_, ?_⟩
    · have childDF := congrArg (fun c : Cpu => c.flags.df) kept
      change u.flags.df = child.flags.df at childDF
      change u.flags.df = s.flags.df
      exact childDF
    · simp only [List.cons_append, List.nil_append, List.length_cons, List.length_append, List.length_nil] at *
      omega

    · have testGranted : Granted g initial (observe u (instructionAt 20)) := by
        change Granted g initial ⟨u.rip, 3, none, none⟩
        rw [at20.here]
        exact no_data_grant entry 20
      intro event member
      simp only [List.mem_append, List.mem_singleton] at member
      rcases member with h | h | h | h | h | h | h
      · exact h ▸ cmpGrant
      · exact h ▸ no_data_grant entry 17
      · exact h ▸ no_data_grant entry 18
      · exact h ▸ call_event_grant entry .candidateLAN
      · exact childGranted event h
      · exact h ▸ testGranted
      · exact h ▸ no_data_grant entry 21

end Discv5.IPFits.X86_64
