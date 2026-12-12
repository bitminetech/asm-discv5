import ImportedProofs.Discv5SendWhoareyouX86_64.SendScalar

namespace Discv5.SendWhoareyou.X86_64.ZeroSchedule

open X86 Crypto.Baseline Crypto.X86_64
open Discv5.Zero.X86_64

def Accesses (e : Observation) : AccessEvent where
  reads p := (∃ i < e.width, p = e.fetch + BitVec.ofNat 64 i) ∨
    ∃ a n, e.read = some (a, n) ∧ ∃ i < n, p = a + BitVec.ofNat 64 i
  writes p := e.write = some p
  releases _ := False
  changesProtection _ := False

inductive Scheduled (base stop : Val) {scope : BorrowScope} (env : Environment scope) :
    Nat → Cpu → List Observation → Cpu → Prop where
  | nil (tick s) : Scheduled base stop env tick s [] s
  | next {tick : Nat} {s out : Cpu} {op : Instr} {tail : List Observation}
      (live : s.ms = none) (notReturn : s.rip ≠ stop)
      (fetched : Discv5.Zero.X86_64.fetch base {s with mem := env.memory tick s} = some op)
      (writeFrame : ∀ p, (observe s op).write ≠ some p →
        (X86.step op {s with mem := env.memory tick s}).mem.read p = (env.memory tick s).read p)
      (authorized : CallAccess scope (Accesses (observe s op)))
      (race : ¬DataRace (Accesses (observe s op)) (env.event tick s))
      (later : Scheduled base stop env (tick + 1) (X86.step op {s with mem := env.memory tick s}) tail out) :
      Scheduled base stop env tick s (observe s op :: tail) out

theorem authority {e : Observation} {scope : BorrowScope}
    (image : ∀ i < e.width, scope.protected (e.fetch + BitVec.ofNat 64 i))
    (read : ∀ a n, e.read = some (a, n) → ∀ i < n, scope.protected (a + BitVec.ofNat 64 i))
    (write : ∀ a, e.write = some a → scope.exclusive a) :
    CallAccess scope (Accesses e) := by
  refine ⟨?_, write, fun _ h => h, fun _ h => h⟩
  rintro _ (⟨i, hi, rfl⟩ | ⟨addr, n, present, i, hi, rfl⟩)
  · exact image i hi
  · exact read addr n present i hi

theorem decode_member {bytes : List UInt8} {i : Instr} (decoded : Discv5.Zero.X86_64.decode bytes = some i) :
    i ∈ Discv5.Zero.X86_64.instructions := by
  unfold Discv5.Zero.X86_64.decode at decoded
  split at decoded
  all_goals simp_all [Discv5.Zero.X86_64.instructions]

private theorem rep_step (s : Cpu) (live : s.ms = none) (positive : s.regs.rcx ≠ 0) :
    X86.step zeroBytes s =
      {s with
        regs := {s.regs with rcx := s.regs.rcx - 1, rdi := s.regs.rdi + (if s.flags.df then -1 else 1)}
        mem := s.mem.write s.regs.rdi (s.regs.rax.setWidth 8 &&& 255#8)} := by
  have applies : repApplies .rep .stos = true := rfl
  simp [zeroBytes, X86.step, Cpu.stopped, live, Op.lockIllegal, applies, RepPrefix.terminates,
    Regs.get, Regs.set, Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.writeMem,
    stringIter, Value.writeView, Value.trunc, Size.mask, Size.bytes, Mem.writeSize, Mem.writeN]
  exact positive

theorem bytes_overlay {base : Val} {s : Cpu} {m : Mem} {op : Instr}
    (loaded : Discv5.Zero.X86_64.fetch base s = some op)
    (same : ∀ i < Discv5.Zero.X86_64.image.length, m.read (base + BitVec.ofNat 64 i) =
      s.mem.read (base + BitVec.ofNat 64 i)) :
    Discv5.Zero.X86_64.fetch base {s with mem := m} = some op := by
  have image : memoryImage base m = memoryImage base s.mem := by
    apply List.map_congr_left
    intro i inside
    rw [same _ (List.mem_range.mp inside)]
  simpa only [Discv5.Zero.X86_64.fetch, image] using loaded

theorem step_overlay {s : Cpu} {m : Mem} {op : Instr} {scope : BorrowScope}
    (live : s.ms = none) (known : op ∈ Discv5.Zero.X86_64.instructions)
    (grant : CallAccess scope (Accesses (observe s op)))
    (agrees : KeepsBorrowed scope s.mem.read m.read) :
    let native := X86.step op s
    let actual := X86.step op {s with mem := m}
    actual = {native with mem := actual.mem} ∧
      KeepsBorrowed scope native.mem.read actual.mem.read ∧
      ∀ p, (observe s op).write ≠ some p → actual.mem.read p = m.read p := by
  have running : ({s with mem := m} : Cpu).ms = none := live
  simp only [Discv5.Zero.X86_64.instructions, List.mem_cons, List.not_mem_nil, or_false] at known
  rcases known with rfl | rfl | rfl | rfl | rfl
  · rw [loadCounter, step_mov_reg_reg .q .rcx .rsi live, step_mov_reg_reg .q .rcx .rsi running]
    exact ⟨rfl, agrees, fun _ _ => rfl⟩
  · rw [clear, step_xor_reg_reg .d .rax .rax live, step_xor_reg_reg .d .rax .rax running]
    exact ⟨rfl, agrees, fun _ _ => rfl⟩
  · by_cases zero : s.regs.rcx = 0
    · rw [iterationExit _ live zero, iterationExit _ running zero]
      exact ⟨rfl, agrees, fun _ _ => rfl⟩
    · have stored : (observe s zeroBytes).write = some s.regs.rdi := by
        simp only [observe, zeroBytes, if_neg zero]
      rw [rep_step _ live zero, rep_step _ running zero]
      refine ⟨rfl, ?_, ?_⟩
      · intro p held
        change (m.write s.regs.rdi (s.regs.rax.setWidth 8 &&& 255#8)).read p =
          (s.mem.write s.regs.rdi (s.regs.rax.setWidth 8 &&& 255#8)).read p
        by_cases hit : p = s.regs.rdi
        · subst p
          simp
        · rw [Mem.read_write_ne _ _ _ _ hit, Mem.read_write_ne _ _ _ _ hit]
          exact agrees _ held
      · intro p outside
        rw [stored] at outside
        apply Mem.read_write_ne
        exact fun hit => outside (congrArg some hit.symm)
  · rw [setResult, step_mov_reg_reg .q .rax .rdi live, step_mov_reg_reg .q .rax .rdi running]
    exact ⟨rfl, agrees, fun _ _ => rfl⟩
  · have same : m.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
      apply Discv5.Reseed.X86_64.read_word_congr
      intro i hi
      exact agrees _ (grant.1 _ (.inr ⟨_, _, rfl, i, hi, rfl⟩))
    by_cases allowed : canonical (s.mem.readSize .q s.regs.rsp) = true
    · have allowedOverlay : canonical (m.readSize .q s.regs.rsp) = true := same ▸ allowed
      rw [ret, step_ret_taken live allowed, step_ret_taken running allowedOverlay]
      have value : ({s with mem := m} : Cpu).readMem .q (s.regs.get .rsp) = s.readMem .q (s.regs.get .rsp) := same
      rw [value]
      exact ⟨rfl, agrees, fun _ _ => rfl⟩
    · have cannot : canonical (s.mem.readSize .q s.regs.rsp) = false := by simpa using allowed
      have cannotOverlay : canonical (m.readSize .q s.regs.rsp) = false := by rwa [same]
      simp only [ret, X86.step, Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true,
        if_false, Op.lockIllegal, Cpu.readMem, Regs.get, cannot, cannotOverlay, Cpu.halt]
      exact ⟨rfl, agrees, fun _ _ => rfl⟩

theorem stable {base stop : Val} {s out : Cpu} {trace : List Observation} {scope : BorrowScope}
    (run : Discv5.Zero.X86_64.Retires base stop s trace out) (env : Environment scope)
    (code : ∀ i < Discv5.Zero.X86_64.image.length, scope.protected (base + BitVec.ofNat 64 i))
    (authorized : ∀ e ∈ trace, CallAccess scope (Accesses e))
    (tick : Nat) (m : Mem) (held : KeepsBorrowed scope s.mem.read m.read) :
    ∃ mem, Scheduled base stop env tick {s with mem := m} trace {out with mem := mem} ∧
      KeepsBorrowed scope out.mem.read mem.read := by
  induction run generalizing tick m with
  | done => exact ⟨m, .nil _ _, held⟩
  | @next s out op tail live notReturn fetched later ih =>
    let current := {s with mem := m}
    let incoming := env.memory tick current
    have same : KeepsBorrowed scope s.mem.read incoming.read := held.trans (env.keeps tick current)
    have sameImage : ∀ i < Discv5.Zero.X86_64.image.length,
        incoming.read (base + BitVec.ofNat 64 i) = s.mem.read (base + BitVec.ofNat 64 i) :=
      fun i within => same _ (code i within)
    have actualFetch := bytes_overlay fetched sameImage
    have known : op ∈ Discv5.Zero.X86_64.instructions := by
      dsimp only [Discv5.Zero.X86_64.fetch] at fetched
      split at fetched
      · exact decode_member fetched
      · contradiction
    have rights := authorized _ List.mem_cons_self
    obtain ⟨core, stable, frame⟩ := step_overlay live known rights same
    obtain ⟨finalMem, remaining, finalStable⟩ :=
      ih (fun e h => authorized e (List.mem_cons_of_mem _ h)) (tick + 1) _ stable
    have observed : observe current op = observe s op := by
      unfold observe
      split <;> rfl
    have noRace : ¬DataRace (Accesses (observe s op)) (env.event tick current) :=
      borrow_accesses_race_free scope _ _ rights (env.permitted tick current)
    rw [← core] at remaining
    have exec : Scheduled base stop env tick current (observe current op :: tail) {out with mem := finalMem} := by
      refine Scheduled.next (s := current) (op := op) live notReturn actualFetch ?_ rights ?_ remaining
      · simpa only [observed] using frame
      · simpa only [observed] using noRace
    rw [observed] at exec
    exact ⟨finalMem, exec, finalStable⟩

end Discv5.SendWhoareyou.X86_64.ZeroSchedule
