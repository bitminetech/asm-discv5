import ImportedProofs.Discv5ChallengeNew.X86_64.FindNative

namespace Discv5.ChallengeNew.X86_64

open X86 Crypto.Baseline Crypto.X86_64
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)

def storeData (o : StoreBE.X86_64.Observation) : List DataAccess :=
  copyData ⟨o.fetch, o.width, o.read, o.write⟩

private theorem storeReads (o : StoreBE.X86_64.Observation) {p : Val}
    (read : ObservedByte (storeData o) false p) : (storeAccess o).reads p :=
  copyReads ⟨o.fetch, o.width, o.read, o.write⟩ read

private theorem storeWrites (o : StoreBE.X86_64.Observation) {p : Val}
    (write : ObservedByte (storeData o) true p) : (storeAccess o).writes p :=
  copyWrites ⟨o.fetch, o.width, o.read, o.write⟩ write

private def shiftCL : Instr := ⟨.shift .shr .q (.reg .rax) .cl, 3⟩

private theorem store_form {i : Instr} (member : i ∈ StoreBE.X86_64.instructions)
    (ordinary : i ≠ shiftCL) : Random.X86_64.Supported i := by
  simp only [StoreBE.X86_64.instructions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inl (.scalar ⟨.lea .q .rcx { index := some .rdx, scale := .s8 }, rfl⟩)
  · exact .inl (.scalar ⟨.bin .test .q (.reg .rcx) (.reg .rcx), rfl⟩)
  · exact .inl (.scalar ⟨.branch .e 17, rfl⟩)
  · exact .inl (.scalar ⟨.bin .sub .q (.reg .rcx) (.imm 8), rfl⟩)
  · exact .inl (.scalar ⟨.mov .q (.reg .rax) (.reg .rsi), rfl⟩)
  · exact (ordinary rfl).elim
  · exact .inl (.scalar ⟨.mov .b (.mem {base := some .rdi}) (.reg .rax), rfl⟩)
  · exact .inl (.scalar ⟨.count true .q (.reg .rdi), rfl⟩)
  · exact .inl (.scalar ⟨.jump (-22), rfl⟩)
  · exact .inl (.scalar ⟨.ret, rfl⟩)

private theorem store_observed {i : Instr} (member : i ∈ StoreBE.X86_64.instructions)
    (ordinary : i ≠ shiftCL) (v : Cpu) :
    Random.X86_64.accesses i v = some (storeData (StoreBE.X86_64.observe v i)) := by
  simp only [StoreBE.X86_64.instructions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | exact (ordinary rfl).elim | simp [Random.X86_64.accesses,
      Random.X86_64.selectSize, Hash.X86_64.accesses, dataAccesses, operandAccess,
      StoreBE.X86_64.observe, storeData, copyData, Ea.addr, Ea.offset, Regs.get, Size.bytes]

private theorem store_member {v : Cpu} {i : Instr} (observed : (StoreBE.X86_64.observe v i).leaf = true) :
    i ∈ StoreBE.X86_64.instructions := by
  unfold StoreBE.X86_64.observe at observed
  split at observed <;>
    have h := List.any_eq_true.mp observed <;>
    obtain ⟨j, member, yes⟩ := h <;> exact of_decide_eq_true yes ▸ member

private theorem shift_mem (v : Cpu) (m : Mem) (live : v.ms = none) :
    step shiftCL {v with mem := m} = {step shiftCL v with mem := m} := by
  simp [shiftCL, step, Cpu.stopped, live, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg,
    Cpu.setReg, Cpu.setRip, Cpu.undefBit, Cpu.setFlags, Regs.get]
  split <;> rfl

private theorem store_effect {v : Cpu} {m : Mem} {i : Instr}
    (member : i ∈ StoreBE.X86_64.instructions) (live : v.ms = none) (forward : v.flags.df = false)
    (same : ReadsAgree (storeData (StoreBE.X86_64.observe v i)) v.mem m) :
    ∃ effect : MemoryEffect,
      (∀ p, effect.touches p → (storeAccess (StoreBE.X86_64.observe v i)).writes p) ∧
      (step i v).mem = effect.apply v.mem ∧
      step i {v with mem := m} = {step i v with mem := effect.apply m} := by
  by_cases shift : i = shiftCL
  · subst i
    exact ⟨.none, fun _ bad => bad.elim, (StoreBE.X86_64.shift_effect v live).2.2.1, shift_mem v m live⟩
  · obtain ⟨effect, writes, frame, overlay⟩ := Random.X86_64.effect_of i v m _
      (store_form member shift) live forward (store_observed member shift v) same
    exact ⟨effect, fun _ h => storeWrites _ (writes _ h), frame, overlay⟩

private theorem store_fetch_overlay {s v : Cpu} {sha d a} (entry : Entry s sha d a) {i : Instr}
    (got : StoreBE.X86_64.fetch (storeBase s.rip) v = some i) (m : Mem)
    (kept : KeepsBorrowed (scope s sha) v.mem.read m.read) :
    StoreBE.X86_64.fetch (storeBase s.rip) {v with mem := m} = some i := by
  have resident : storeCode s ∈ codeRegions s sha := by simp [storeCode, codeRegions]
  have image : StoreBE.X86_64.memoryImage (storeBase s.rip) m =
      StoreBE.X86_64.memoryImage (storeBase s.rip) v.mem := by
    unfold StoreBE.X86_64.memoryImage
    apply List.map_congr_left
    intro j inside
    apply congrArg UInt8.ofBitVec
    exact kept _ (.inl (shared_code resident (caller_region_contains_offset _
      (entry.codeValid _ resident) j (List.mem_range.mp inside))))
  simpa [StoreBE.X86_64.fetch, image] using got

inductive StoreSchedule {scope : BorrowScope} (env : Environment scope) (base : Val) :
    Nat → Cpu → List StoreBE.X86_64.Observation → Cpu → Prop
  | nil (tick : Nat) (s : Cpu) : StoreSchedule env base tick s [] s
  | step {tick : Nat} {s next t : Cpu} {i : Instr} {o : StoreBE.X86_64.Observation} {tail} :
      s.ms = none → StoreBE.X86_64.fetch base {s with mem := env.memory tick s} = some i →
      StoreBE.X86_64.observe {s with mem := env.memory tick s} i = o →
      X86.step i {s with mem := env.memory tick s} = next →
      (∀ p, ¬(storeAccess o).writes p → next.mem.read p = (env.memory tick s).read p) →
      ¬DataRace (storeAccess o) (env.event tick s) →
      StoreSchedule env base (tick + 1) next tail t →
      StoreSchedule env base tick s (o :: tail) t

theorem store_schedule {s v t : Cpu} {sha d a} {trace}
    (entry : Entry s sha d a) (run : StoreBE.X86_64.Retires (storeBase s.rip) trace v t)
    (forward : v.flags.df = false)
    (grants : ∀ o ∈ trace, CallAccess (scope s sha) (storeAccess o) ∧ o.leaf = true)
    (env : Environment (scope s sha)) (tick : Nat) (m : Mem)
    (preserved : KeepsBorrowed (scope s sha) v.mem.read m.read) :
    ∃ final, StoreSchedule env (storeBase s.rip) tick {v with mem := m} trace {t with mem := final} ∧
      KeepsBorrowed (scope s sha) t.mem.read final.read := by
  induction run generalizing tick m with
  | stop => exact ⟨m, .nil _ _, preserved⟩
  | @next v t i tail live fetched rest ih =>
    let actual := {v with mem := m}
    let peer := env.memory tick actual
    let receipt := StoreBE.X86_64.observe v i
    obtain ⟨grant, leaf⟩ := grants receipt List.mem_cons_self
    have same := preserved.trans (env.keeps tick actual)
    have retry := store_fetch_overlay entry fetched peer same
    have shape := store_member leaf
    obtain ⟨effect, touched, memEq, next⟩ := store_effect shape live forward
      (fun _ read => same _ (grant.1 _ (storeReads receipt read)))
    have keepAfter : KeepsBorrowed (scope s sha) (X86.step i v).mem.read (effect.apply peer).read := by
      rw [memEq]
      exact effect.keeps same
    have allowed := (by decide +kernel : ∀ j ∈ StoreBE.X86_64.instructions,
      NodeAdd.X86_64.platformOrdinary j.op = true) i shape
    have unchanged : (X86.step i v).flags.df = v.flags.df := by
      have projected := ordinary_platform v i allowed
      simp only [platformState, Prod.mk.injEq] at projected
      exact projected.2.2.2.2.2
    have df := unchanged.trans forward
    obtain ⟨last, replay, result⟩ := ih df (fun o present => grants o (List.mem_cons_of_mem _ present))
      (tick + 1) (effect.apply peer) keepAfter
    refine ⟨last, .step live retry ?_ next ?_ ?_ replay, result⟩
    · unfold StoreBE.X86_64.observe
      split <;> rfl
    · intro p outside
      exact effect.frame _ _ (fun write => outside (touched _ write))
    · exact borrow_accesses_race_free _ _ _ grant (env.permitted tick actual)

end Discv5.ChallengeNew.X86_64
