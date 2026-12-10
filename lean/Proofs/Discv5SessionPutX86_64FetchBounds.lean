import Proofs.Discv5SessionPutX86_64Bounded
namespace Discv5.SessionPut.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

private theorem own_spans : offsets.all (fun k =>
    match decode (Image.x86_64.drop k) with
    | none => false
    | some i => decide (k + i.len ≤ Image.x86_64.length)) = true := by decide +kernel
private theorem find_spans : Discv5.SessionFind.X86_64.offsets.all (fun k =>
    match Discv5.SessionFind.X86_64.decode (Discv5.SessionFind.Image.x86_64.drop k) with
    | none => false
    | some i => decide (k + i.len ≤ Discv5.SessionFind.Image.x86_64.length)) = true := by decide +kernel
private theorem copy_spans : Discv5.Copy.X86_64.offsets.all (fun k =>
    match Discv5.Copy.X86_64.decode (Discv5.Copy.Image.x86_64.drop k) with
    | none => false
    | some i => decide (k + i.len ≤ Discv5.Copy.Image.x86_64.length)) = true := by decide +kernel

private theorem pc_offset (base pc : Address) :
    base + BitVec.ofNat 64 (pc - base).toNat = pc := by
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [BitVec.add_comm, BitVec.sub_add_cancel]

theorem fetched_image_byte {base : Address} {s : Cpu} {i : Instr}
    (images : Images base s) (fetched : fetch base s = some i) :
    ∀ j < i.len, ImageByte base (s.rip + BitVec.ofNat 64 j) := by
  unfold fetch at fetched
  dsimp only at fetched
  split at fetched
  next inOwn =>
    split at fetched
    next member =>
      rw [images.1] at fetched
      have bound := (List.all_eq_true.mp own_spans) _ member
      rw [fetched] at bound
      simp only [decide_eq_true_eq] at bound
      intro j hj
      left
      refine ⟨(s.rip - base).toNat + j, by omega, ?_⟩
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, pc_offset]
    next => contradiction
  next outOwn =>
    split at fetched
    next inCopy =>
      unfold Discv5.Copy.X86_64.fetch at fetched
      dsimp only at fetched
      split at fetched
      next member =>
        rw [images.2.2.2] at fetched
        have bound := (List.all_eq_true.mp copy_spans) _ member
        rw [fetched] at bound
        simp only [decide_eq_true_eq] at bound
        intro j hj
        right; right; right
        refine ⟨(s.rip - copyTarget base).toNat + j, by omega, ?_⟩
        rw [BitVec.ofNat_add, ← BitVec.add_assoc, pc_offset]
      next => contradiction
    next outCopy =>
      unfold Discv5.SessionFind.X86_64.fetch at fetched
      dsimp only at fetched
      split at fetched
      next inFind =>
        split at fetched
        next member =>
          rw [images.2.1] at fetched
          have bound := (List.all_eq_true.mp find_spans) _ member
          rw [fetched] at bound
          simp only [decide_eq_true_eq] at bound
          intro j hj
          right; left
          refine ⟨(s.rip - findTarget base).toNat + j, by omega, ?_⟩
          rw [BitVec.ofNat_add, ← BitVec.add_assoc, pc_offset]
        next => contradiction
      next outFind =>
        obtain ⟨site, here⟩ := equal_fetch_site fetched
        have actual := Discv5.Model.ByteEqual.X86_64.fetch_instruction images.2.2.1 site here
        have same : i = Discv5.Model.ByteEqual.X86_64.instructions[site.val]! := Option.some.inj (fetched.symm.trans actual)
        subst i
        have all : ∀ site : Fin 14, Discv5.Model.ByteEqual.X86_64.offsets[site.val]! +
            Discv5.Model.ByteEqual.X86_64.instructions[site.val]!.len ≤
              Discv5.Model.ByteEqual.Image.x86_64Bytes.length := by decide +kernel
        intro j hj
        right; right; left
        refine ⟨Discv5.Model.ByteEqual.X86_64.offsets[site.val]! + j, by have := all site; omega, ?_⟩
        change s.rip + BitVec.ofNat 64 j = equalTarget base + BitVec.ofNat 64 (Discv5.Model.ByteEqual.X86_64.offsets[site.val]! + j)
        rw [BitVec.ofNat_add, ← BitVec.add_assoc]
        simpa [Discv5.Model.ByteEqual.X86_64.sitePC] using congrArg (fun pc : Address => pc + BitVec.ofNat 64 j) here


theorem classified_observe_fetch (s : Cpu) (i : Instr) (classified : Classified i) :
    (observe s i).pc = s.rip ∧ (observe s i).length = i.len := by
  rcases classified with own | find | equal | copy
  · simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at own
    rcases own with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | (constructor <;> rfl) | (by_cases zero : s.regs.rcx = 0#64 <;> simp [Discv5.Copy.X86_64.copyBytes, observe, zero])
  · simp only [Discv5.SessionFind.X86_64.instructions, List.mem_cons, List.not_mem_nil, or_false] at find
    rcases find with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | (constructor <;> rfl) | (by_cases zero : s.regs.rcx = 0#64 <;> simp [Discv5.Copy.X86_64.copyBytes, observe, zero])
  · simp only [Discv5.Model.ByteEqual.X86_64.instructions, List.mem_cons, List.not_mem_nil, or_false] at equal
    rcases equal with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | (constructor <;> rfl) | (by_cases zero : s.regs.rcx = 0#64 <;> simp [Discv5.Copy.X86_64.copyBytes, observe, zero])
  · simp only [Discv5.Copy.X86_64.instructions, List.mem_cons, List.not_mem_nil, or_false] at copy
    rcases copy with rfl | rfl | rfl | rfl
    all_goals first | (constructor <;> rfl) | (by_cases zero : s.regs.rcx = 0#64 <;> simp [Discv5.Copy.X86_64.copyBytes, observe, zero])


theorem replay_fetch_image {base stop : Address} {s t : Cpu} {events : List Access}
    (run : Replay base stop s events t) (images : Images base s) (clear : s.flags.df = false)
    (safe : ∀ e ∈ events, CodeWriteSafe base e) :
    ∀ e ∈ events, ∀ j < e.length, ImageByte base (e.pc + BitVec.ofNat 64 j) := by
  induction run with
  | done => simp
  | @next u v i tail live away fetched rest ih =>
    have classified := fetched_classified images.1 images.2.1 images.2.2.1 fetched
    have ambient := classified_step_ambient u i live clear classified
    have nextClear : (step i u).flags.df = false :=
      (congrArg (fun x => x.2.2.2.2.2.1) ambient).trans clear
    have nextImages : Images base (step i u) := by
      apply images_transfer base u (step i u) images
      intro q inImage
      apply memory_step_frame (classified_memory_form classified) live clear
      intro p n write j hj equal
      exact (safe _ (List.mem_cons_self ..) p n write j hj) (equal ▸ inImage)
    intro e member j hj
    simp only [List.mem_cons] at member
    rcases member with rfl | later
    · have span := fetched_image_byte images fetched
      simpa only [(classified_observe_fetch u i classified).1, (classified_observe_fetch u i classified).2] using span j (by simpa only [(classified_observe_fetch u i classified).2] using hj)
    · exact ih nextImages nextClear (fun e member => safe e (List.mem_cons_of_mem _ member)) e later j hj


theorem entry_fetch_and_write_permissions {authority : Discv5.SessionFind.X86_64.Authority}
    {g1 g2 : Discv5.Copy.X86_64.Grants} {stop : Address} {s : Cpu}
    (p : PayloadPolicy authority g1 g2 stop s) (source : CopySources s) (clock : ClockSource s)
    (keys : KeySources s) (regions : FrameRegions s)
    (lower : 128 ≤ s.regs.rsp.toNat) (upper : s.regs.rsp.toNat + 8 ≤ 2^64)
    (images : Images s.rip s) (separate : ImagesSeparate s) (clear : s.flags.df = false)
    (executable : ∀ q, ImageByte s.rip q → authority.exec q)
    (writable : ∀ q, (Discv5.SessionPut.ExpectedX86_64.privateStack s).Contains q ∨
      (Discv5.SessionPut.ExpectedX86_64.outputSlot s).Contains q → authority.write q) :
    ∃ t events, Replay s.rip stop s events t ∧ t.rip = stop ∧
      events.length ≤ 157585 ∧
      ∀ e ∈ events,
        (∀ j < e.length, ImageByte s.rip (e.pc + BitVec.ofNat 64 j) ∧ authority.exec (e.pc + BitVec.ofNat 64 j)) ∧
        (∀ q n, e.write = some (q, n) → ∀ j < n,
          ((Discv5.SessionPut.ExpectedX86_64.privateStack s).Contains (q + BitVec.ofNat 64 j) ∨
            (Discv5.SessionPut.ExpectedX86_64.outputSlot s).Contains (q + BitVec.ofNat 64 j)) ∧
          authority.write (q + BitVec.ofNat 64 j)) := by
  obtain ⟨t, events, run, pc, effect, frame, abi, length, progress⟩ :=
    entry_bounded_progress p source clock keys regions lower upper images separate clear
  have bounds := (progress t events run).2.2.1
  have fetches := replay_fetch_image run images clear
    (fun e member => bounded_write_safe s e separate (bounds e member))
  refine ⟨t, events, run, pc, length, ?_⟩
  intro e member
  exact ⟨fun j hj => ⟨fetches e member j hj, executable _ (fetches e member j hj)⟩,
    fun q n write j hj => ⟨bounds e member q n write j hj, writable _ (bounds e member q n write j hj)⟩⟩

end Discv5.SessionPut.X86_64
