import Proofs.Discv5IPFitsX86_64PrepareGrants
import Proofs.Discv5IPFitsX86_64Limits

namespace Discv5.IPFits.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in read_word_unchanged)
set_option maxRecDepth 6500
set_option maxHeartbeats 1800000

theorem limits_guard_trace_granted {g : Grants} {initial s : Cpu} (entry : Entry g initial) (cursor : Cursor initial 13 s)
    (args : Arguments initial s) (state : s.regs.rax = stateBase initial) :
    ∃ t trace, Replay initial.rip (returnPC initial) s trace t ∧
      Cursor initial (if limitsDisabled initial then 72 else 16) t ∧
      Arguments initial t ∧ t.regs.rax = stateBase initial ∧ t.flags.df = s.flags.df ∧ trace.length = 3 ∧
      ∀ event ∈ trace, Granted g initial event := by
  let bucket := stateBase initial + 0x808#64
  let table := stateBase initial + 0x810#64
  have b : ({base := some .rax, disp := 0x808} : Ea).addr s (s.rip + 7#64) = bucket := by
    change s.regs.rax + 0#64 + 0x808#64 = _
    rw [BitVec.add_zero, state]
  obtain ⟨read, at14⟩ := cursor.loadWord (j := 14) entry .rcx {base := some .rax, disp := 0x808}
    bucket 7 (by decide) rfl b rfl rfl
  let a := moveValue s .rcx (s.mem.readSize .q bucket) (sitePC initial.rip 14)
  let v := mergeLimits a table (sitePC initial.rip 15)
  have stateA : a.regs.rax = stateBase initial := state
  have pc : a.rip + 7#64 = sitePC initial.rip 15 := by
    have here : a.rip = sitePC initial.rip 14 := rfl
    rw [here, next_pc _ 14 15 7 (by decide)]
  have effect : step (instructionAt 14) a = v := by
    have localEffect := step_or_reg_op (s := a) (len := 7) .q .rcx false
      (.mem {base := some .rax, disp := 0x810}) at14.live (by decide)
    rw [show instructionAt 14 = ⟨.bin .or .q (.reg .rcx) (.mem {base := some .rax, disp := 0x810}), 7⟩ from rfl,
      localEffect]
    simp only [Cpu.readOperand, pc]
    have full (value : Val) : value &&& 18446744073709551615#64 = value := BitVec.and_allOnes
    simp [v, mergeLimits, Cpu.getReg, Cpu.readMem, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
      Cpu.undefBit, Oracle.draw, Regs.get, Value.trunc, Value.writeView, Size.mask, full, Ea.offset, table, stateA]
  have merged := at14.retireAt entry effect
  have at15 : Cursor initial 15 v := at14.keep rfl rfl rfl rfl
  have first : a.regs.rcx = (policy initial).bucketLimit := by
    change s.mem.readSize .q bucket = _
    simpa [bucket, policy] using policy_word entry cursor.memory (off := 0) (by decide)
  have second : a.mem.readSize .q table = (policy initial).tableLimit := by
    have word := policy_word entry at14.memory (off := 8) (by decide)
    have addr : stateBase initial + 0x808#64 + BitVec.ofNat 64 8 = table := by
      rw [BitVec.add_assoc]
      rfl
    rw [addr] at word
    exact word
  have tested : Cc.e.eval v.flags = limitsDisabled initial := by
    have full (value : Val) : value &&& (18446744073709551615 : Val) = value := BitVec.and_allOnes
    change (Flags.logic .q (a.regs.rcx ||| a.mem.readSize .q table) (a.oracle.bits a.oracle.cursor) a.flags).zf = _
    rw [first, second]
    simp only [Flags.logic, Flags.fromResult, Value.isZero, Value.trunc, Size.mask, limitsDisabled]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, Bool.and_eq_true]
    rw [full]
    exact BitVec.or_eq_zero_iff
  obtain ⟨jump, resume⟩ := at15.branchAt (yes := 72) (no := 16) entry .e 6 237 (limitsDisabled initial)
    tested rfl rfl rfl
  have g0 : Granted g initial ⟨sitePC initial.rip 13, 7, some (bucket, 8), none⟩ := by
    refine ⟨caller_code_grant entry 13, ?_, ?_⟩
    · intro p width same
      simp only [Option.some.injEq, Prod.mk.injEq] at same
      obtain ⟨rfl, rfl⟩ := same.symm
      apply read_grant entry
      right; right; left
      intro j fit
      exact offset_in (policy_valid entry) (by change j < 40; omega)
    · simp
  have g1 : Granted g initial ⟨sitePC initial.rip 14, 7, some (table, 8), none⟩ := by
    refine ⟨caller_code_grant entry 14, ?_, ?_⟩
    · intro p width same
      simp only [Option.some.injEq, Prod.mk.injEq] at same
      obtain ⟨rfl, rfl⟩ := same.symm
      apply read_grant entry
      right; right; left
      intro j fit
      have pos : table + BitVec.ofNat 64 j = (policyLoan initial).base + BitVec.ofNat 64 (8+j) := by
        change stateBase initial + 0x810#64 + BitVec.ofNat 64 j =
          (stateBase initial + 0x808#64) + BitVec.ofNat 64 (8+j)
        bv_omega
      rw [pos]
      exact offset_in (policy_valid entry) (by change 8 + j < 40; omega)
    · simp
  have g2 : Granted g initial ⟨sitePC initial.rip 15, 6, none, none⟩ := no_data_grant entry 15
  refine ⟨_, _, read.append (merged.append jump), resume, ⟨args.candidate, args.bucket, args.exclude, args.state⟩,
    state, rfl, rfl, ?_⟩
  intro event member
  simp only [List.mem_append, List.mem_singleton] at member
  rcases member with h | h | h
  · exact h ▸ g0
  · subst event
    change Granted g initial ⟨a.rip, 7, some (({base := some .rax, disp := 0x810} : Ea).addr a (a.rip + 7#64), 8), none⟩
    have ea : ({base := some .rax, disp := 0x810} : Ea).addr a (a.rip + 7#64) = table := by
      change a.regs.rax + 0#64 + 0x810#64 = _
      rw [BitVec.add_zero, stateA]
    rw [ea]
    exact g1
  · subst event
    exact g2

end Discv5.IPFits.X86_64
