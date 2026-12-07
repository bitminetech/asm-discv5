import Models.Discv5IPLANARM64
import Proofs.Discv5IPLAN

namespace Discv5.IPLAN.ARM64

open Arm64

theorem decode_image : Image.arm64.map decode = instructions.map some := by
  decide +kernel

theorem image_fetch {base : Addr} {memory : Arm64.Memory} (loaded : ImageLoaded base memory) (i : Fin 53) :
    (program base).fetchMem memory (base + BitVec.ofNat 64 (4 * i.val)) = some instructions[i.val]! := by
  have decoding : ∀ j : Fin 53, decode Image.arm64[j.val]! = some instructions[j.val]! := by
    decide +kernel
  obtain ⟨aligned, executable, word⟩ := loaded i
  simpa only [Program.fetchMem, aligned, if_pos, executable, word] using decoding i

private theorem sum_sub64 (a b : Addr) :
    (AddWithCarry64 a (~~~b) true).1 = a - b := by
  change (1#65 + ((~~~b).zeroExtend 65 + a.zeroExtend 65)).truncate 64 = a - b
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.truncate, BitVec.zeroExtend,
    BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_not]
  have aBound := a.isLt
  have bBound := b.isLt
  omega

private theorem sum_sub32 (a b : BitVec 32) :
    (AddWithCarry32 a (~~~b) true).1 = a - b := by
  change (1#33 + ((~~~b).zeroExtend 33 + a.zeroExtend 33)).truncate 32 = a - b
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.truncate, BitVec.zeroExtend,
    BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_not]
  have aBound := a.isLt
  have bBound := b.isLt
  omega

theorem cmp64_eq (a b : Addr) :
    (AddWithCarry64 a (~~~b) true).2.z = (a == b) := by
  change ((AddWithCarry64 a (~~~b) true).1 == 0) = (a == b)
  rw [sum_sub64]
  cases h : (a == b)
  · have neq : a ≠ b := by simpa using h
    have nonzero : a - b ≠ 0#64 := by
      intro z
      exact neq (by simpa [z] using (BitVec.sub_add_cancel a b).symm)
    simp [nonzero]
  · exact (beq_iff_eq.mp h) ▸ by simp

theorem cmp32_eq (a b : BitVec 32) :
    (AddWithCarry32 a (~~~b) true).2.z = (a == b) := by
  change ((AddWithCarry32 a (~~~b) true).1 == 0) = (a == b)
  rw [sum_sub32]
  cases h : (a == b)
  · have neq : a ≠ b := by simpa using h
    have nonzero : a - b ≠ 0#32 := by
      intro z
      exact neq (by simpa [z] using (BitVec.sub_add_cancel a b).symm)
    simp [nonzero]
  · exact (beq_iff_eq.mp h) ▸ by simp

theorem ldr64_effect (base : Addr) (s : State) (dst src : BitVec 5) (off : Addr)
    (readable : s.mem.canRead (s.readReg64 (.gpr src) + off) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false (.gpr dst) (.Offset (.gpr src) off)) s =
      (s.writeReg64 (.gpr dst) (s.mem.read64 (s.readReg64 (.gpr src) + off))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    evalAddrMode, readable, Memory.readSized, State.writeReg]

theorem ldr8_effect (base : Addr) (s : State) (dst src : BitVec 5) (off : Addr)
    (readable : s.mem.canRead (s.readReg64 (.gpr src) + off) 1 = true) :
    (program base).evalInst (.ldr .W32 .B8 false (.gpr dst) (.Offset (.gpr src) off)) s =
      (s.writeReg64 (.gpr dst) ((s.mem.read8 (s.readReg64 (.gpr src) + off)).zeroExtend 64)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    evalAddrMode, readable, Memory.readSized, State.writeReg, BitVec.setWidth_setWidth]

def ReadGranted (state : State) (instruction : Instr) : Prop :=
  ∀ address width, (observe state instruction).read = some (address, width) →
    state.mem.canRead address width = true

@[simp] theorem kept_pc (s : State) (pc : Addr) : kept (s.setPC pc) = kept s := rfl
@[simp] theorem kept_advance (s : State) : kept s.advancePC = kept s := rfl
@[simp] theorem kept_flags (s : State) (flags : PState) : kept (s.setPState flags) = kept s := rfl

private theorem kept_write (s : State) (i : BitVec 5) (v : Addr) (scratch : Volatile i) :
    kept (s.writeReg64 (.gpr i) v) = kept s := by
  have nonzero : (i == 31#5) = false := by
    by_cases equal : i = 31#5
    · subst i
      simp [Volatile] at scratch
    · simpa using equal
  simp only [kept, State.writeReg64, nonzero, Bool.false_eq_true, if_false]
  congr
  funext j
  by_cases discard : j.toNat ≤ 6 ∨ j = 9#5
  · simp [discard]
  · have distinct : j ≠ i := fun eq => discard (eq.symm ▸ scratch)
    simp [discard, RegFile.read, RegFile.write, distinct]

theorem kept_writeReg (s : State) (w : Arm64.Width) (i : BitVec 5) (v : Addr) (scratch : Volatile i) :
    kept (s.writeReg w (.gpr i) v) = kept s := kept_write _ _ _ scratch

theorem kept_link {a b : State} (same : kept a = kept b) :
    a.readReg64 .lr = b.readReg64 .lr := congrArg (fun s => s.readReg64 .lr) same

theorem fetch_observed (s : State) (i : Instr) : (observe s i).pc = s.pc := rfl

theorem replay_append {base stop : Addr} {a b c : State} {left right : List Observation}
    (x : Replay base stop a left b) (y : Replay base stop b right c) :
    Replay base stop a (left ++ right) c := by
  induction x with
  | done => exact y
  | next run before fetch _ ih => exact .next run before fetch (ih y)

theorem retire_at {base stop : Addr} {s : State} (i : Fin 53)
    (image : ImageLoaded base s.mem) (running : s.status = .Running)
    (first : s.pc ≠ stop) (pc : s.pc = base + BitVec.ofNat 64 (4 * i.val)) :
    Replay base stop s [observe s instructions[i.val]!] ((program base).evalInst instructions[i.val]! s) :=
  .next running first (pc ▸ image_fetch image i) (.done _)

theorem replay_unique {base stop : Addr} {s t u : State} {left right : List Observation}
    (a : Replay base stop s left t) (leftReturns : t.pc = stop)
    (b : Replay base stop s right u) (rightReturns : u.pc = stop) : t = u ∧ left = right := by
  induction a generalizing u right with
  | done =>
    cases b with
    | done => exact ⟨rfl, rfl⟩
    | next _ first _ _ => exact False.elim (first leftReturns)
  | next _ first fetched _ ih =>
    cases b with
    | done => exact False.elim (first rightReturns)
    | next _ _ fetched' other =>
      cases Option.some.inj (fetched.symm.trans fetched')
      obtain ⟨rfl, same⟩ := ih leftReturns other rightReturns
      exact ⟨rfl, congrArg (List.cons _) same⟩

theorem replay_native {base stop : Addr} {s t : State} {trace : List Observation}
    (run : Replay base stop s trace t) : StepsUntil (program base) (fun current => current.pc = stop) s t := by
  induction run with
  | done => exact .refl _
  | next running before fetched _ ih => exact .step before (.exec running fetched) ih


private theorem keep0 (s : State) (w : Arm64.Width) (v : Addr) : kept (s.writeReg w .x0 v) = kept s :=
  kept_writeReg _ _ _ _ (by decide +kernel)
private theorem keep1 (s : State) (w : Arm64.Width) (v : Addr) : kept (s.writeReg w .x1 v) = kept s :=
  kept_writeReg _ _ _ _ (by decide +kernel)
private theorem keep2 (s : State) (w : Arm64.Width) (v : Addr) : kept (s.writeReg w .x2 v) = kept s :=
  kept_writeReg _ _ _ _ (by decide +kernel)
private theorem keep3 (s : State) (w : Arm64.Width) (v : Addr) : kept (s.writeReg w .x3 v) = kept s :=
  kept_writeReg _ _ _ _ (by decide +kernel)
private theorem keep4 (s : State) (w : Arm64.Width) (v : Addr) : kept (s.writeReg w .x4 v) = kept s :=
  kept_writeReg _ _ _ _ (by decide +kernel)
private theorem keep5 (s : State) (w : Arm64.Width) (v : Addr) : kept (s.writeReg w .x5 v) = kept s :=
  kept_writeReg _ _ _ _ (by decide +kernel)
private theorem keep6 (s : State) (w : Arm64.Width) (v : Addr) : kept (s.writeReg w .x6 v) = kept s :=
  kept_writeReg _ _ _ _ (by decide +kernel)
private theorem keep9 (s : State) (w : Arm64.Width) (v : Addr) : kept (s.writeReg w .x9 v) = kept s :=
  kept_writeReg _ _ _ _ (by decide +kernel)

attribute [local simp] keep0 keep1 keep2 keep3 keep4 keep5 keep6 keep9

private theorem readFrame64 (base : Addr) (s : State) (dst src : BitVec 5) (off : Addr)
    (grant : ReadGranted s (.ldr .W64 .X64 false (.gpr dst) (.Offset (.gpr src) off)))
    (scratch : Volatile dst) :
    kept ((program base).evalInst (.ldr .W64 .X64 false (.gpr dst) (.Offset (.gpr src) off)) s) = kept s := by
  rw [ldr64_effect base s dst src off (grant _ _ rfl), kept_advance]
  exact kept_write _ _ _ scratch

private theorem readFrame8 (base : Addr) (s : State) (dst src : BitVec 5) (off : Addr)
    (grant : ReadGranted s (.ldr .W32 .B8 false (.gpr dst) (.Offset (.gpr src) off)))
    (scratch : Volatile dst) :
    kept ((program base).evalInst (.ldr .W32 .B8 false (.gpr dst) (.Offset (.gpr src) off)) s) = kept s := by
  rw [ldr8_effect base s dst src off (grant _ _ rfl), kept_advance]
  exact kept_write _ _ _ scratch

set_option maxHeartbeats 1500000 in
set_option linter.unusedSimpArgs false in
theorem leaf_frame (base : Addr) (s : State) (i : Instr) (member : i ∈ instructions)
    (grant : ReadGranted s i) : kept ((program base).evalInst i s) = kept s := by
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact readFrame64 _ _ _ _ _ grant (by decide +kernel)
    | exact readFrame8 _ _ _ _ _ grant (by decide +kernel)
    | (simp [Program.evalInst, execInstWithSvc, evalAddSub, evalLogical]
       <;> first | rfl | (split <;> rfl))

theorem Replay.keeps {base stop : Addr} {s t : State} {trace : List Observation}
    (run : Replay base stop s trace t)
    (allowed : ∀ event ∈ trace, event.instruction ∈ instructions)
    (readable : ∀ event ∈ trace, ∀ a w, event.read = some (a,w) →
      s.mem.canRead a w = true) :
    kept t = kept s := by
  induction run with
  | done => rfl
  | @next before final i tail running first fetched rest ih =>
    have permitted := allowed (observe before i) List.mem_cons_self
    have instruction : (observe before i).instruction = i := rfl
    rw [instruction] at permitted
    have leaf := leaf_frame base before i permitted (readable _ List.mem_cons_self)
    have memory := congrArg State.mem leaf
    exact (ih (fun event member => allowed event (List.mem_cons_of_mem _ member))
      (fun event member a w pair => memory.symm ▸ readable event (List.mem_cons_of_mem _ member) a w pair)).trans leaf

end Discv5.IPLAN.ARM64
