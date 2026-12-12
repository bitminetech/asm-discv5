import ImportedProofs.Discv5ChallengeNew.X86_64.Chain

namespace Discv5.ChallengeNew.X86_64

open X86 Crypto.Baseline Crypto.X86_64
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)

def copyData (o : Copy.X86_64.Observation) : List DataAccess :=
  (o.read.toList.map (fun w => ⟨false, w.1, w.2⟩)) ++
    (o.write.toList.map (fun p => ⟨true, p, 1⟩))

theorem copyReads (o : Copy.X86_64.Observation) {p : Val}
    (read : ObservedByte (copyData o) false p) : (copyAccess o).reads p := by
  obtain ⟨access, listed, kind, i, bound, rfl⟩ := read
  rcases List.mem_append.mp listed with list | list
  · obtain ⟨⟨address, bytes⟩, present, rfl⟩ := List.mem_map.mp list
    exact .inr ⟨address, bytes, Option.mem_toList.mp present, i, bound, rfl⟩
  · obtain ⟨q, _, rfl⟩ := List.mem_map.mp list
    cases kind

theorem copyWrites (o : Copy.X86_64.Observation) {p : Val}
    (write : ObservedByte (copyData o) true p) : (copyAccess o).writes p := by
  obtain ⟨access, listed, kind, i, bound, rfl⟩ := write
  rcases List.mem_append.mp listed with list | list
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp list
    cases kind
  · obtain ⟨q, present, rfl⟩ := List.mem_map.mp list
    have zero : i = 0 := by simpa using bound
    simpa [zero] using Option.mem_toList.mp present

theorem copyFetched {base : Val} {s : Cpu} {i : Instr}
    (got : Copy.X86_64.fetch base s = some i) : i ∈ Copy.X86_64.instructions := by
  dsimp only [Copy.X86_64.fetch] at got
  split at got
  · exact Copy.X86_64.decode_member got
  · contradiction

theorem copySupported {i : Instr} (member : i ∈ Copy.X86_64.instructions) :
    Random.X86_64.Supported i := by
  simp only [Copy.X86_64.instructions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact .inl (.scalar ⟨.mov .q (.reg .rcx) (.reg .rdx), rfl⟩)
  · exact .inl (.copy rfl)
  · exact .inl (.scalar ⟨.mov .q (.reg .rax) (.reg .rdi), rfl⟩)
  · exact .inl (.scalar ⟨.ret, rfl⟩)

theorem copyObserved {i : Instr} (member : i ∈ Copy.X86_64.instructions) (v : Cpu) :
    Random.X86_64.accesses i v = some (copyData (Copy.X86_64.observe v i)) := by
  simp only [Copy.X86_64.instructions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · rfl
  · by_cases done : v.regs.rcx = 0#64
    · simp [Random.X86_64.accesses, Random.X86_64.selectSize, Hash.X86_64.accesses,
        Copy.X86_64.copyBytes, Copy.X86_64.observe, copyData, done]
    · simp [Random.X86_64.accesses, Random.X86_64.selectSize, Hash.X86_64.accesses,
        Copy.X86_64.copyBytes, Copy.X86_64.observe, copyData, done]
  · rfl
  · rfl

theorem copyForward {i : Instr} (member : i ∈ Copy.X86_64.instructions)
    (v : Cpu) (live : v.ms = none) (forward : v.flags.df = false) :
    (step i v).flags.df = false := by
  simp only [Copy.X86_64.instructions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · change (step (move .rcx .rdx) v).flags.df = false
    rw [step_move _ live]
    exact forward
  · by_cases zero : v.regs.rcx = 0#64
    · rw [Copy.X86_64.iterationExit _ live zero]; exact forward
    · rw [Copy.X86_64.iteration _ live forward zero]; exact forward
  · change (step (move .rax .rdi) v).flags.df = false
    rw [step_move _ live]
    exact forward
  · by_cases good : X86.canonical (v.mem.readSize .q (v.regs.get .rsp)) = true
    · rw [show Copy.X86_64.ret = returnInst by rfl, step_return v live good]
      exact forward
    · simp [Copy.X86_64.ret, step, Cpu.stopped, live, good, Cpu.readMem, Cpu.halt, forward]

theorem copy_fetch_overlay {s v : Cpu} {sha d a} (entry : Entry s sha d a)
    {i : Instr} (got : Copy.X86_64.fetch (copyBase s.rip) v = some i)
    (m : Mem) (kept : KeepsBorrowed (scope s sha) v.mem.read m.read) :
    Copy.X86_64.fetch (copyBase s.rip) {v with mem := m} = some i := by
  have resident : copyCode s ∈ codeRegions s sha := by simp [copyCode, codeRegions]
  have image : Copy.X86_64.memoryImage (copyBase s.rip) m =
      Copy.X86_64.memoryImage (copyBase s.rip) v.mem := by
    unfold Copy.X86_64.memoryImage
    apply List.map_congr_left
    intro i inside
    apply congrArg UInt8.ofBitVec
    exact kept _ (.inl (shared_code resident (caller_region_contains_offset _
      (entry.codeValid _ resident) i (List.mem_range.mp inside))))
  simpa [Copy.X86_64.fetch, image] using got

inductive CopySchedule {scope : BorrowScope} (env : Environment scope) (base stop : Val) :
    Nat → Cpu → List Copy.X86_64.Observation → Cpu → Prop
  | nil (tick : Nat) (s : Cpu) : CopySchedule env base stop tick s [] s
  | step {tick : Nat} {s next t : Cpu} {i : Instr} {o : Copy.X86_64.Observation} {tail} :
      s.ms = none → s.rip ≠ stop → Copy.X86_64.fetch base {s with mem := env.memory tick s} = some i →
      Copy.X86_64.observe {s with mem := env.memory tick s} i = o →
      X86.step i {s with mem := env.memory tick s} = next →
      (∀ p, ¬(copyAccess o).writes p → next.mem.read p = (env.memory tick s).read p) →
      ¬DataRace (copyAccess o) (env.event tick s) →
      CopySchedule env base stop (tick + 1) next tail t →
      CopySchedule env base stop tick s (o :: tail) t

theorem copy_schedule {s u v t : Cpu} {sha d a} {trace}
    (entry : Entry s sha d a)
    (run : Copy.X86_64.Retires (copyBase s.rip) (Copy.X86_64.continuation u) v trace t)
    (forward : v.flags.df = false)
    (grants : ∀ o ∈ trace, CallAccess (scope s sha) (copyAccess o))
    (env : Environment (scope s sha)) (tick : Nat) (m : Mem)
    (preserved : KeepsBorrowed (scope s sha) v.mem.read m.read) :
    ∃ final, CopySchedule env (copyBase s.rip) (Copy.X86_64.continuation u) tick
      {v with mem := m} trace {t with mem := final} ∧
      KeepsBorrowed (scope s sha) t.mem.read final.read := by
  induction run generalizing tick m with
  | done => exact ⟨m, .nil _ _, preserved⟩
  | @next v t i tail live before fetched rest ih =>
    let actual := {v with mem := m}
    let peer := env.memory tick actual
    let receipt := Copy.X86_64.observe v i
    have grant := grants receipt List.mem_cons_self
    have same := preserved.trans (env.keeps tick actual)
    have retry := copy_fetch_overlay entry fetched peer same
    have shape := copyFetched fetched
    obtain ⟨effect, touched, memEq, next⟩ := Random.X86_64.effect_of i v peer
      (copyData receipt) (copySupported shape) live forward (copyObserved shape v)
      (fun _ read => same _ (grant.1 _ (copyReads receipt read)))
    have keepAfter : KeepsBorrowed (scope s sha) (X86.step i v).mem.read (effect.apply peer).read := by
      rw [memEq]
      exact effect.keeps same
    obtain ⟨last, replay, result⟩ := ih (copyForward shape v live forward)
      (fun o present => grants o (List.mem_cons_of_mem _ present)) (tick + 1) (effect.apply peer) keepAfter
    refine ⟨last, .step live before retry ?_ next ?_ ?_ replay, result⟩
    · rcases i with ⟨op, len⟩
      cases op <;> rfl
    · intro p outside
      exact effect.frame _ _ (fun write => outside (copyWrites receipt (touched _ write)))
    · exact borrow_accesses_race_free _ _ _ grant (env.permitted tick actual)

end Discv5.ChallengeNew.X86_64
