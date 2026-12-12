import ImportedProofs.Discv5PacketDecode.X86_64.Placement

namespace Discv5.PacketDecode.X86_64.CopySchedule

open X86 Crypto.Baseline Crypto.X86_64
open Discv5.Copy.X86_64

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
      (fetched : Discv5.Copy.X86_64.fetch base {s with mem := env.memory tick s} = some op)
      (writeFrame : ∀ p, (observe s op).write ≠ some p →
        (X86.step op {s with mem := env.memory tick s}).mem.read p = (env.memory tick s).read p)
      (authorized : CallAccess scope (Accesses (observe s op)))
      (race : ¬DataRace (Accesses (observe s op)) (env.event tick s))
      (later : Scheduled base stop env (tick + 1) (X86.step op {s with mem := env.memory tick s}) tail out) :
      Scheduled base stop env tick s (observe s op :: tail) out

theorem authority {g : Grants} {s : Cpu} {e : Observation} {scope : BorrowScope}
    (granted : Granted g s e)
    (image : ∀ p, (code s).Contains p → scope.protected p)
    (source : ∀ p, (Discv5.Copy.X86_64.source s).Contains p → scope.protected p)
    (stack : ∀ p, (Discv5.Copy.X86_64.stack s).Contains p → scope.protected p)
    (target : ∀ p, (destination s).Contains p → scope.exclusive p) :
    CallAccess scope (Accesses e) := by
  refine ⟨?_, ?_, fun _ h => h, fun _ h => h⟩
  · rintro _ (⟨i, hi, rfl⟩ | ⟨addr, n, permission, i, hi, rfl⟩)
    · exact image _ (granted.1 i hi).1
    · rcases (granted.2.1 addr n permission i hi).1 with h | h
      · exact source _ h
      · exact stack _ h
  · exact fun p permission => target p (granted.2.2 p permission).1

theorem bytes_overlay {base : Val} {s : Cpu} {m : Mem} {op : Instr}
    (loaded : Discv5.Copy.X86_64.fetch base s = some op)
    (same : ∀ i < Discv5.Copy.Image.x86_64.length, m.read (base + BitVec.ofNat 64 i) =
      s.mem.read (base + BitVec.ofNat 64 i)) :
    Discv5.Copy.X86_64.fetch base {s with mem := m} = some op := by
  have image : memoryImage base m = memoryImage base s.mem := by
    apply List.map_congr_left
    intro i inside
    rw [same _ (List.mem_range.mp inside)]
  simpa only [Discv5.Copy.X86_64.fetch, image] using loaded

private theorem copy_iteration (s : Cpu) (live : s.ms = none) (positive : s.regs.rcx ≠ 0) :
    X86.step copyBytes s =
      let advance := if s.flags.df then -1 else 1
      {s with
        regs := {s.regs with rcx := s.regs.rcx - 1, rsi := s.regs.rsi + advance, rdi := s.regs.rdi + advance}
        mem := s.mem.write s.regs.rdi (s.mem.read s.regs.rsi)} := by
  have applies : repApplies .rep .movs = true := rfl
  simp [copyBytes, X86.step, Cpu.stopped, live, Op.lockIllegal, applies, RepPrefix.terminates,
    Regs.get, Regs.set, Cpu.setReg, Cpu.setRip, Cpu.writeMem, Cpu.readMem,
    stringIter, Value.writeView, Size.bytes, Mem.writeSize, Mem.writeN, Mem.readSize, Mem.readN]
  exact positive

theorem step_overlay {s : Cpu} {m : Mem} {op : Instr} {scope : BorrowScope}
    (live : s.ms = none) (known : op ∈ Discv5.Copy.X86_64.instructions)
    (grant : CallAccess scope (Accesses (observe s op)))
    (agrees : KeepsBorrowed scope s.mem.read m.read) :
    let native := X86.step op s
    let actual := X86.step op {s with mem := m}
    actual = {native with mem := actual.mem} ∧
      KeepsBorrowed scope native.mem.read actual.mem.read ∧
      ∀ p, (observe s op).write ≠ some p → actual.mem.read p = m.read p := by
  have running : ({s with mem := m} : Cpu).ms = none := live
  simp only [Discv5.Copy.X86_64.instructions, List.mem_cons, List.not_mem_nil, or_false] at known
  rcases known with rfl | rfl | rfl | rfl
  · rw [loadCounter, step_mov_reg_reg .q .rcx .rdx live, step_mov_reg_reg .q .rcx .rdx running]
    exact ⟨rfl, agrees, fun _ _ => rfl⟩
  · by_cases zero : s.regs.rcx = 0
    · rw [iterationExit _ live zero, iterationExit _ running zero]
      exact ⟨rfl, agrees, fun _ _ => rfl⟩
    · have source : (observe s copyBytes).read = some (s.regs.rsi, 1) := by
        simp only [observe, copyBytes, if_neg zero]
      have stored : (observe s copyBytes).write = some s.regs.rdi := by
        simp only [observe, copyBytes, if_neg zero]
      have same : m.read s.regs.rsi = s.mem.read s.regs.rsi := by
        apply agrees
        apply grant.1
        exact .inr ⟨_, _, source, 0, by decide, by simp⟩
      rw [copy_iteration _ live zero, copy_iteration _ running zero]
      refine ⟨rfl, ?_, ?_⟩
      · intro p held
        change (m.write s.regs.rdi (m.read s.regs.rsi)).read p =
          (s.mem.write s.regs.rdi (s.mem.read s.regs.rsi)).read p
        rw [same]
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
      apply Mem.readN_congr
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
    (run : Discv5.Copy.X86_64.Retires base stop s trace out) (env : Environment scope)
    (code : ∀ i < Discv5.Copy.Image.x86_64.length, scope.protected (base + BitVec.ofNat 64 i))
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
    have sameImage : ∀ i < Discv5.Copy.Image.x86_64.length,
        incoming.read (base + BitVec.ofNat 64 i) = s.mem.read (base + BitVec.ofNat 64 i) :=
      fun i within => same _ (code i within)
    have actualFetch := bytes_overlay fetched sameImage
    have known : op ∈ Discv5.Copy.X86_64.instructions := by
      dsimp only [Discv5.Copy.X86_64.fetch] at fetched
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

theorem completed {s out : Cpu} {trace : List Observation} {scope : BorrowScope} {g : Grants}
    (ready : Discv5.Copy.X86_64.Entry g s) (run : Completed s out trace) (env : Environment scope)
    (images : ∀ p, (code s).Contains p → scope.protected p)
    (inputs : ∀ p, (source s).Contains p → scope.protected p)
    (returns : ∀ p, (stack s).Contains p → scope.protected p)
    (outputs : ∀ p, (destination s).Contains p → scope.exclusive p)
    (tick : Nat) (m : Mem) (held : KeepsBorrowed scope s.mem.read m.read) :
    ∃ mem, Scheduled s.rip (continuation s) env tick {s with mem := m} trace {out with mem := mem} ∧
      KeepsBorrowed scope out.mem.read mem.read := by
  have authorized := (_root_.X86_64.discv5_copy.equal.memorySafety _ _ _ _ ready run).1
  apply stable run.1 env _ _ tick m held
  · intro i within
    apply images
    exact Crypto.ARM64.Imported.caller_region_contains_offset
      (⟨s.rip, Discv5.Copy.Image.x86_64.length⟩ : Crypto.Baseline.Region) ready.codeValid i within
  · intro e there
    exact authority (authorized e there) images inputs returns outputs


theorem Scheduled.shared_frame {base stop : Val} {scope : BorrowScope} {env : Environment scope}
    {tick : Nat} {s t : Cpu} {events : List Observation}
    (run : Scheduled base stop env tick s events t)
    (apart : ∀ x, scope.shared x → ¬scope.exclusive x) :
    ∀ x, scope.shared x → t.mem.read x = s.mem.read x := by
  induction run with
  | nil => exact fun _ _ => rfl
  | @next tick s t op tail _ _ _ frame granted _ _ ih =>
    intro x owns
    have noHit : (observe s op).write ≠ some x := fun written =>
      apart x owns (granted.2.1 x written)
    exact (ih x owns).trans ((frame x noHit).trans (env.keeps tick s x (.inl owns)))

end Discv5.PacketDecode.X86_64.CopySchedule

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment)

theorem Entry.copy_scheduled {p : Program} {a : Authority} {initial child out : Cpu}
    {packet : ByteList} {node : EthLibPacket.Networking.Discv5.NodeId}
    {events : List Discv5.Copy.X86_64.Observation}
    (entry : Entry p a initial packet node) (loan : CopyLoan p initial child packet.size)
    (run : Discv5.Copy.X86_64.Completed child out events)
    (peer : Environment (p.scope initial packet.size)) (tick : Nat) (m : Mem)
    (held : KeepsBorrowed (p.scope initial packet.size) child.mem.read m.read) :
    ∃ memory,
      CopySchedule.Scheduled child.rip (Discv5.Copy.X86_64.continuation child) peer tick
        {child with mem := m} events {out with mem := memory} ∧
      KeepsBorrowed (p.scope initial packet.size) out.mem.read memory.read := by
  apply CopySchedule.completed (entry.copy_entry loan) run peer _ loan.sourceHeld
    (fun x h => .inr (loan.stackHeld x h)) loan.destinationHeld tick m held
  intro x h
  apply Or.inl
  apply Program.executable_shared
  exact .inr (.inl (by simpa only [Discv5.Copy.X86_64.code, Program.copyCode, loan.pc,
    Discv5.Baseline.Region.Contains, Region.Contains] using h))

end Discv5.PacketDecode.X86_64
