import Proofs.Discv5NodeAddX86_64ContractProgress

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 8192

/-- Every boundary of this concrete segment, including its initial and final state,
satisfies the stack assertion. -/
inductive StackSegment (base stop : Val) (safe : Cpu → Prop) :
    Cpu → List Access → Cpu → Prop where
  | done {s : Cpu} (valid : safe s) : StackSegment base stop safe s [] s
  | next {s t : Cpu} {i : Instr} {events : List Access}
      (valid : safe s) (live : s.ms = none) (inside : s.rip ≠ stop)
      (fetched : linkedFetch base s = some i)
      (rest : StackSegment base stop safe (step i s) events t) :
      StackSegment base stop safe s (observe s i :: events) t

theorem StackSegment.first {base stop : Val} {safe : Cpu → Prop} {s t : Cpu} {events : List Access}
    (run : StackSegment base stop safe s events t) : safe s := by
  cases run with
  | done valid => exact valid
  | next valid _ _ _ _ => exact valid

theorem StackSegment.replay {base stop : Val} {safe : Cpu → Prop} {s t : Cpu} {events : List Access}
    (run : StackSegment base stop safe s events t) : Replay base stop s events t := by
  induction run with
  | done => exact .done _
  | next _ live inside fetched _ ih => exact .next live inside fetched ih

theorem StackSegment.prefix {base stop : Val} {safe : Cpu → Prop} {s t u : Cpu} {whole part : List Access}
    (run : StackSegment base stop safe s whole t) (initial : Replay base stop s part u)
    (limit : part.length ≤ whole.length) : safe u := by
  induction initial generalizing whole t with
  | done => exact run.first
  | next _ _ fetched _ ih =>
    cases run with
    | done => simp at limit
    | next _ _ _ actual remaining =>
      cases Option.some.inj (fetched.symm.trans actual)
      exact ih remaining (by simpa using limit)

theorem StackSegment.completedPrefix {base stop : Val} {safe : Cpu → Prop}
    {s t u : Cpu} {whole part : List Access}
    (run : StackSegment base stop safe s whole t) (returned : t.rip = stop)
    (initial : Replay base stop s part u) : safe u := by
  obtain ⟨suffix, eq, _⟩ := initial.completion_suffix run.replay returned
  apply run.prefix initial
  rw [eq, List.length_append]
  omega

theorem prefix_stack_at_depth {g : Grants} {s t : Cpu} (entry : Entry g s enr) {n : Nat}
    (fit : n ≤ 192) (ptr : t.regs.rsp = s.regs.rsp - BitVec.ofNat 64 n)
    (running : t.rip ≠ continuation s) : prefixStackSafe s t := by
  have lower := entry.stackLower
  have width : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    omega
  have noWrap : (BitVec.ofNat 64 n).toNat ≤ s.regs.rsp.toNat := by
    rw [width]
    omega
  unfold prefixStackSafe
  rw [if_neg running]
  change (s.regs.rsp - 192#64).toNat ≤ t.regs.rsp.toNat ∧ t.regs.rsp.toNat ≤ s.regs.rsp.toNat
  rw [ptr, BitVec.toNat_sub_of_le lower, BitVec.toNat_sub_of_le noWrap, width]
  change s.regs.rsp.toNat - 192 ≤ s.regs.rsp.toNat - n ∧ _
  omega

end Discv5.NodeAdd.X86_64
