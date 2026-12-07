import Proofs.Discv5StoreBEX86_64Contract

namespace Discv5.StoreBE.X86_64
open X86

private theorem may_readN {m m' : Mem} (p : Val) (n : Nat)
    (same : ∀ i, i < n → m.read (p + BitVec.ofNat 64 i) = m'.read (p + BitVec.ofNat 64 i)) :
    m.readN p n = m'.readN p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have front : m.read p = m'.read p := by simpa using same 0 (by omega)
    have rest (i : Nat) (inside : i < n) :
        m.read (p + 1#64 + BitVec.ofNat 64 i) = m'.read (p + 1#64 + BitVec.ofNat 64 i) := by
      rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      exact same (1 + i) (by omega)
    simp only [Mem.readN, front]
    exact congrArg (fun v : Val => (v <<< 8) ||| (m'.read p).setWidth 64) (ih _ rest)

private theorem fetch_peer {base : Val} {original patched : Cpu} {a : Val} {b : BitVec 8}
    (related : RelatedPatch original patched a b)
    (outside : ∀ i, i < 31 → base + BitVec.ofNat 64 i ≠ a) :
    fetch base patched = fetch base original := by
  have pc := congrArg Cpu.rip related.1
  have bytes : memoryImage base patched.mem = memoryImage base original.mem := by
    unfold memoryImage
    apply List.map_congr_left
    intro i member
    rw [related.2, Mem.read_write_ne _ _ _ _ (outside i (List.mem_range.mp member))]
  unfold fetch
  rw [pc, bytes]

private theorem observe_mem (s : Cpu) (m : Mem) (i : Instr) :
    observe { s with mem := m } i = observe s i := by
  unfold observe
  split <;> rfl

private theorem write_commute (m : Mem) (a p : Val) (b v : BitVec 8) (apart : a ≠ p) :
    ReadEq ((m.write a b).write p v) ((m.write p v).write a b) := by
  intro q
  by_cases left : q = a
  · subst q
    simp [apart]
  · by_cases right : q = p
    · subst q
      simp [apart.symm]
    · simp [left, right]

private theorem storeState (s : Cpu) (running : s.ms = none) :
    step ⟨.mov .b (.mem { base := some .rdi }) (.reg .rax), 2⟩ s =
      { s with mem := s.mem.write s.regs.rdi (s.regs.rax.setWidth 8), rip := s.rip + 2#64 } := by
  have low (v : BitVec 64) : (v &&& 255#64).setWidth 8 = v.setWidth 8 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_and]
    change (v.toNat &&& (2 ^ 8 - 1)) % 2 ^ 8 = _
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
  simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Regs.get, Ea.addr, Ea.offset,
    Mem.writeSize, Mem.writeN, Value.trunc, Size.mask, low]

private theorem return_mem_change (s : Cpu) (m : Mem) (running : s.ms = none)
    (stack : m.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp) :
    step ⟨.ret, 1⟩ { s with mem := m } = { step ⟨.ret, 1⟩ s with mem := m } := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.readMem, Cpu.setReg, Regs.get,
    Cpu.halt, stack]
  split <;> rfl

private theorem neutral_mem (s : Cpu) (m : Mem) (inst : Instr) (running : s.ms = none)
    (leaf : inst ∈ instructions) (neutral : (observe s inst).read = none ∧ (observe s inst).write = none) :
    step inst { s with mem := m } = { step inst s with mem := m } := by
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at leaf
  rcases leaf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try simp [observe] at neutral
  all_goals simp [step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit,
    Cpu.setRipChecked, Cpu.halt, Ea.offset]
  all_goals split <;> simp_all
  all_goals split <;> rfl

private theorem step_peer {s t : Cpu} {a : Val} {b : BitVec 8}
    (related : RelatedPatch s t a b) (running : s.ms = none)
    (inst : Instr) (leaf : inst ∈ instructions)
    (noRead : ∀ addr count, (observe s inst).read = some (addr, count) →
      ∀ j, j < count → addr + BitVec.ofNat 64 j ≠ a)
    (noWrite : ∀ addr, (observe s inst).write = some addr → a ≠ addr) :
    RelatedPatch (step inst s) (step inst t) a b := by
  let m := t.mem
  have clean : t = { s with mem := m } := related.1
  have memory : ReadEq m (s.mem.write a b) := related.2
  rw [clean]
  by_cases read : inst = ⟨.ret, 1⟩
  · subst inst
    have slot : m.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
      apply may_readN
      intro j bound
      rw [memory, Mem.read_write_ne _ _ _ _ (noRead _ _ rfl j bound)]
    rw [return_mem_change s m running slot]
    have same : (step ⟨.ret, 1⟩ s).mem = s.mem := by
      simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.readMem, Cpu.setReg, Regs.get, Cpu.halt]
      split <;> rfl
    constructor
    · rfl
    · change ReadEq m ((step ⟨.ret, 1⟩ s).mem.write a b)
      rw [same]
      exact memory
  by_cases store : inst = ⟨.mov .b (.mem { base := some .rdi }) (.reg .rax), 2⟩
  · subst inst
    rw [storeState s running, storeState { s with mem := m } running]
    constructor
    · rfl
    · exact fun p => (readEq_patch memory _ _ p).trans (write_commute _ _ _ _ _ (noWrite _ rfl) p)
  have neutral : (observe s inst).read = none ∧ (observe s inst).write = none := by
    simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at leaf
    rcases leaf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
    | contradiction
    | exact ⟨rfl, rfl⟩
  rw [neutral_mem s m inst running leaf neutral]
  have sameMem : (step inst s).mem = s.mem := by
    have sameStep := neutral_mem s s.mem inst running leaf neutral
    have h := congrArg Cpu.mem sameStep
    exact h
  constructor
  · rfl
  · change ReadEq m ((step inst s).mem.write a b)
    rw [sameMem]
    exact memory

theorem retires_patch {base : Val} {start finish : Cpu} {trace : List Observation}
    (run : Retires base trace start finish) (a : Val) (b : BitVec 8)
    (code : ∀ i, i < 31 → base + BitVec.ofNat 64 i ≠ a)
    (leaf : ∀ e ∈ trace, e.leaf = true)
    (read : ∀ e ∈ trace, ∀ p n, e.read = some (p, n) → ∀ i, i < n → p + BitVec.ofNat 64 i ≠ a)
    (write : ∀ e ∈ trace, ∀ p, e.write = some p → a ≠ p)
    (patchedStart : Cpu) (initial : RelatedPatch start patchedStart a b) :
    ∃ patchedFinish, Retires base trace patchedStart patchedFinish ∧ RelatedPatch finish patchedFinish a b := by
  induction run generalizing patchedStart with
  | stop => exact ⟨patchedStart, .stop _, initial⟩
  | @next s t i tail running fetched _ ih =>
    have restricted : i ∈ instructions := by
      have safe := leaf _ List.mem_cons_self
      unfold observe at safe
      have inList : instructions.any (fun candidate => decide (i = candidate)) = true := by
        split at safe <;> exact safe
      obtain ⟨member, present, eq⟩ := List.any_eq_true.mp inList
      exact (of_decide_eq_true eq).symm ▸ present
    have same := step_peer initial running i restricted (read _ List.mem_cons_self) (write _ List.mem_cons_self)
    obtain ⟨later, remaining, related⟩ :=
      ih (fun e h => leaf e (List.mem_cons_of_mem _ h)) (fun e h => read e (List.mem_cons_of_mem _ h))
        (fun e h => write e (List.mem_cons_of_mem _ h)) _ same
    have live : patchedStart.ms = none := (congrArg Cpu.ms initial.1).trans running
    have mapped := (fetch_peer initial code).trans fetched
    have observed : observe patchedStart i = observe s i :=
      (congrArg (fun state => observe state i) initial.1).trans (observe_mem _ _ _)
    refine ⟨later, ?_, related⟩
    exact observed ▸ Retires.next live mapped remaining

end Discv5.StoreBE.X86_64
