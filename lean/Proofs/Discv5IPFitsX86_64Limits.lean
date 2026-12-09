import Proofs.Discv5IPFitsX86_64Prepare

namespace Discv5.IPFits.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in read_word_unchanged)

set_option maxRecDepth 4000

theorem policy_valid {g : Grants} {initial : Cpu} (entry : Entry g initial) : (policyLoan initial).Valid := by
  have fit := entry.tableValid
  change (stateBase initial + 0x808#64).toNat + 40 ≤ 2^64
  rw [BitVec.toNat_add]
  change ((stateBase initial).toNat + 0x808) % 2^64 + 40 ≤ 2^64
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem policy_word {g : Grants} {initial s : Cpu} (entry : Entry g initial) (stable : stableBytes initial s)
    {off : Nat} (fits : off + 8 ≤ 40) :
    s.mem.readSize .q (stateBase initial + 0x808#64 + BitVec.ofNat 64 off) =
      initial.mem.readSize .q (stateBase initial + 0x808#64 + BitVec.ofNat 64 off) := by
  apply read_word_unchanged
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply stable
  exact entry.distinctStack (policyLoan initial) (by simp [codeLoans, inputLoans]) _
    (offset_in (policy_valid entry) (by change off + i < 40; omega))

def limitsDisabled (s : Cpu) : Bool := (policy s).bucketLimit == 0 && (policy s).tableLimit == 0

def mergeLimits (s : Cpu) (address pc : Val) : Cpu :=
  let out := s.regs.rcx ||| s.mem.readSize .q address
  let (af, next) := s.undefBit
  ((next.setFlags (Flags.logic .q out af next.flags)).setReg .q .rcx out).setRip pc

theorem limits_guard {g : Grants} {initial s : Cpu} (entry : Entry g initial) (cursor : Cursor initial 13 s)
    (args : Arguments initial s) (state : s.regs.rax = stateBase initial) :
    ∃ t trace, Replay initial.rip (returnPC initial) s trace t ∧
      Cursor initial (if limitsDisabled initial then 72 else 16) t ∧
      Arguments initial t ∧ t.regs.rax = stateBase initial ∧ t.flags.df = s.flags.df ∧ trace.length = 3 := by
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
  exact ⟨_, _, read.append (merged.append jump), resume, ⟨args.candidate, args.bucket, args.exclude, args.state⟩,
    state, rfl, rfl⟩

end Discv5.IPFits.X86_64
