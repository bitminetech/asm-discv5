import ImportedProofs.Discv5ReseedX86_64.Serial

namespace Discv5.Reseed.X86_64
open X86 Crypto.Baseline Crypto.X86_64
open Crypto.ARM64.Imported (DataAccess)
set_option maxHeartbeats 1800000

def WrapperInstruction (i : Instr) : Prop :=
  ScalarLeaf i ∨ ∃ delta, i.op = .call (.rel delta)

theorem decoded_wrapper {bytes offset i} (decoded : decode bytes offset = some i) :
    WrapperInstruction i := by
  unfold decode at decoded
  split at decoded
  · right
    obtain ⟨_, _, tail⟩ := Option.bind_eq_some_iff.mp decoded
    obtain ⟨_, _, tail⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨_, _, tail⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨_, _, tail⟩ := Option.bind_eq_some_iff.mp tail
    rcases Option.some.inj tail with rfl
    exact ⟨_,rfl⟩
  · exact Or.inl (decodeAt_scalar decoded)

theorem fetched_wrapper {base branch s i} (found : fetch base branch s = some i) :
    WrapperInstruction i := by
  unfold fetch at found
  obtain ⟨_, _, tail⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨j, decoded, tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨_, _, tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨_, _, shape⟩ := Option.bind_eq_some_iff.mp tail
  exact Option.some.inj shape ▸ decoded_wrapper decoded

theorem fetched_replace {base branch s i m} (found : fetch base branch s = some i)
    (agrees : ∀ p, DataByte ⟨false, s.rip, i.len⟩ p → m.read p = s.mem.read p) :
    fetch base branch {s with mem := m} = some i := by
  unfold fetch at found ⊢
  obtain ⟨_, code, tail⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨decoded, decode, tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨_, bound, tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨_, bytes, ret⟩ := Option.bind_eq_some_iff.mp tail
  obtain rfl := Option.some.inj ret
  refine Option.bind_eq_some_iff.mpr ⟨_, code, Option.bind_eq_some_iff.mpr ⟨_, decode,
    Option.bind_eq_some_iff.mpr ⟨_, bound, Option.bind_eq_some_iff.mpr ⟨(), ?_, rfl⟩⟩⟩⟩
  have original : (List.range decoded.len).all (fun j =>
       s.mem.read (s.rip + BitVec.ofNat 64 j) == (image branch)[(s.rip-base).toNat+j]!.toBitVec) = true := by
    by_contra fail
    simp only [guard, fail, if_false] at bytes
    cases bytes
  have incoming : (List.range decoded.len).all (fun j =>
       m.read (s.rip + BitVec.ofNat 64 j) == (image branch)[(s.rip-base).toNat+j]!.toBitVec) = true := by
    apply List.all_eq_true.mpr
    intro j member
    rw [agrees _ ⟨j, List.mem_range.mp member, rfl⟩]
    exact List.all_eq_true.mp original j member
  change guard ((List.range decoded.len).all (fun j =>
    m.read (s.rip + BitVec.ofNat 64 j) == (image branch)[(s.rip-base).toNat+j]!.toBitVec) = true) = some ()
  simp only [incoming, guard, if_true]
  rfl

theorem wrapperAccesses_replace (i : Instr) (s : Cpu) (m : Mem) :
    wrapperAccesses i {s with mem := m} = wrapperAccesses i s := by
  cases i with
  | mk op len => cases op <;> rfl

theorem wrapper_effect {i : Instr} {s : Cpu} {m : Mem} {accesses : List DataAccess}
    (supported : WrapperInstruction i) (live : s.ms = none)
    (observed : wrapperAccesses i s = some accesses) (reads : ReadsAgree accesses s.mem m) :
    ∃ effect : MemoryEffect,
      (∀ p, effect.touches p → ObservedByte accesses true p) ∧
      (X86.step i s).mem = effect.apply s.mem ∧
      X86.step i {s with mem := m} = {X86.step i s with mem := effect.apply m} := by
  rcases i with ⟨op,len⟩
  rcases supported with scalar | ⟨delta,direct⟩
  · have ordinary : dataAccesses {op, len} s = some accesses := by
      obtain ⟨form, eq⟩ := scalar
      change op = form.op at eq
      subst op
      cases form <;> exact observed
    exact scalar_memory_effect _ s m accesses scalar ordinary reads
  · change op = .call (.rel delta) at direct
    subst op
    change some [⟨true,s.regs.get .rsp - 8#64,8⟩] = some accesses at observed
    obtain rfl := Option.some.inj observed
    let target := s.rip + BitVec.ofNat 64 len + delta
    cases address : canonical target
    · refine ⟨.none, fun _ h => False.elim h, ?_, ?_⟩
      · simp [X86.step, Cpu.stopped, live, target, address, Cpu.halt, MemoryEffect.apply]
      · simp [X86.step, Cpu.stopped, live, target, address, Cpu.halt, MemoryEffect.apply]
    · let write : MemoryEffect := .write .q (s.regs.get .rsp - 8#64) (s.rip + BitVec.ofNat 64 len)
      refine ⟨write, (fun p ⟨j,hj,whereAt⟩ => ⟨_, List.mem_cons_self, rfl,j,hj,whereAt⟩), ?_, ?_⟩
      · simp [X86.step, Cpu.stopped, live, target, address, Cpu.push, Cpu.writeMem, Cpu.setReg,
          Cpu.setRip, Size.bytes, Value.writeView, write, MemoryEffect.apply]
      · simp [X86.step, Cpu.stopped, live, target, address, Cpu.push, Cpu.writeMem, Cpu.setReg,
          Cpu.setRip, Size.bytes, Value.writeView, write, MemoryEffect.apply]

end Discv5.Reseed.X86_64

namespace Discv5.Reseed.X86_64
open X86 Crypto.Baseline Crypto.X86_64

theorem WrapperPath.schedule {base branch : _} {s out : Cpu} {trace : List Event}
    (run : WrapperPath base branch s trace out) {scope : BorrowScope} (env : Environment scope)
    (owned : ∀ e ∈ trace, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2))
    (tick : Nat) (m : Mem) (initial : KeepsBorrowed scope s.mem.read m.read) :
    ∃ mem, WrapperSchedule base branch env tick {s with mem := m} trace {out with mem := mem} ∧
      KeepsBorrowed scope out.mem.read mem.read := by
  induction run generalizing tick m with
  | nil => exact ⟨m, .nil _ _, initial⟩
  | @cons s next out i accesses tail live fetched executed observed rest ih =>
    let current := {s with mem := m}
    let incoming := env.memory tick current
    have cells : KeepsBorrowed scope s.mem.read incoming.read :=
      initial.trans (env.keeps tick current)
    have localAccess := owned _ List.mem_cons_self
    have nextFetch := fetched_replace fetched (fun p h => cells p (localAccess.1 p (Or.inl h)))
    obtain ⟨effect, modifies, memory, replay⟩ := wrapper_effect (fetched_wrapper fetched) live observed
      (fun p h => cells p (localAccess.1 p (Or.inr h)))
    have nextMem : KeepsBorrowed scope next.mem.read (effect.apply incoming).read := by
      rw [← executed, memory]
      exact MemoryEffect.keeps cells
    obtain ⟨finalMem, scheduled, finalCells⟩ :=
      ih (fun e h => owned e (List.mem_cons_of_mem _ h)) (tick+1) _ nextMem
    refine ⟨finalMem, ?_, finalCells⟩
    refine .cons nextFetch ?_ ?_ ?_
      (borrow_accesses_race_free scope _ _ localAccess (env.permitted tick current)) scheduled
    · rwa [← executed]
    · simpa only [wrapperAccesses_replace] using observed
    · intro p untouched
      exact effect.frame incoming p (fun h => untouched (modifies p h))

end Discv5.Reseed.X86_64
