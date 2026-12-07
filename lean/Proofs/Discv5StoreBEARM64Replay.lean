import Proofs.Discv5StoreBEARM64
import Std.Tactic.BVDecide

namespace Discv5.StoreBE.ARM64
open Arm64

/-- The architectural observation of one fetched instruction. The leaf has a
single data-memory opcode, a byte store with post-increment of X0. -/
structure Observation where
  fetch : BitVec 64
  write : Option (BitVec 64)
  deriving DecidableEq

private def observedWrite (s : State) : Instr → Option (BitVec 64)
  | .str .B8 .x4 (.PostIndex .x0 1) => some (s.readReg64 .x0)
  | _ => none

def observation (prog : Program) (s : State) : Observation :=
  ⟨s.pc, (prog.fetchMem s.mem s.pc).bind (observedWrite s)⟩

/-- Exact step count and observations along a replayed machine path. -/
inductive Retires (prog : Program) : Nat → List Observation → State → State → Prop where
  | refl (s : State) : Retires prog 0 [] s s
  | step {s t final : State} {n : Nat} {trace : List Observation} :
      Step prog s t → Retires prog n trace t final →
      Retires prog (n + 1) (observation prog s :: trace) s final

private theorem Retires.append {prog : Program} {s t u : State} {n m : Nat}
    {left right : List Observation}
    (first : Retires prog n left s t) (second : Retires prog m right t u) :
    Retires prog (m + n) (left ++ right) s u := by
  induction first with
  | refl => exact second
  | step transition _ ih => exact .step transition (ih second)

private def storeSite (base pointer : BitVec 64) : List Observation :=
  [⟨base + 4#64, none⟩, ⟨base + 8#64, none⟩, ⟨base + 12#64, none⟩,
   ⟨base + 16#64, some pointer⟩, ⟨base + 20#64, none⟩]

private def returnSites (base : BitVec 64) : List Observation :=
  [⟨base + 4#64, none⟩, ⟨base + 24#64, none⟩]

def loopTrace (base : BitVec 64) : Nat → BitVec 64 → List Observation
  | 0, _ => returnSites base
  | n + 1, pointer => storeSite base pointer ++ loopTrace base n (pointer + 1#64)

/-- Fetch and write addresses depend only on the entry location, output
pointer, and number of bytes. There are no data-memory reads. -/
def publicTrace (base pointer : BitVec 64) (n : Nat) : List Observation :=
  ⟨base, none⟩ :: loopTrace base n pointer

private theorem observeAt {base : BitVec 64} {s : State} (i : Fin Image.arm64.length)
    (loaded : HasImage base s.mem) (address : s.pc = base + BitVec.ofNat 64 (4 * i.val)) :
    observation (program base) s = ⟨base + BitVec.ofNat 64 (4 * i.val),
      observedWrite s (instructions[i.val]'(by exact i.isLt))⟩ := by
  unfold observation
  rw [address, fetch_instruction loaded i]
  rfl

private theorem stepAt {base : BitVec 64} {s : State} (i : Fin Image.arm64.length)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (address : s.pc = base + BitVec.ofNat 64 (4 * i.val)) :
    Step (program base) s ((program base).evalInst (instructions[i.val]'(by exact i.isLt)) s) := by
  apply Step.exec running
  rw [address]
  exact fetch_instruction loaded i

private theorem ret_path {base : BitVec 64} {s : State}
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (head : s.pc = base + 4#64) (exhausted : s.readReg64 .x3 = 0#64) :
    Retires (program base) 2 (returnSites base) s (executeLoop base 0 s) := by
  let last := (program base).evalInst (.cbz .W64 false .x3 20) s
  have branch : last = s.setPC (base + 24#64) := by
    change (if s.readReg64 .x3 == 0 then _ else _) = _
    simp [exhausted, head, BitVec.add_assoc]
  have stepBranch : Step (program base) s last := stepAt ⟨1, by decide⟩ loaded running head
  have stepReturn : Step (program base) last (executeLoop base 0 s) := by
    change Step (program base) last ((program base).evalInst (.ret .lr) last)
    exact stepAt ⟨6, by decide⟩ (by rwa [branch]) (by rwa [branch]) (by rw [branch]; rfl)
  have ob0 : observation (program base) s = ⟨base + 4#64, none⟩ :=
    observeAt ⟨1, by decide⟩ loaded head
  have ob1 : observation (program base) last = ⟨base + 24#64, none⟩ :=
    observeAt ⟨6, by decide⟩ (by rwa [branch]) (by rw [branch]; rfl)
  simpa only [returnSites, ob0, ob1] using
    Retires.step stepBranch (.step stepReturn (.refl _))

private theorem iteration_path {base : BitVec 64} {s : State}
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (head : s.pc = base + 4#64) (nonzero : s.readReg64 .x3 ≠ 0#64)
    (writable : s.mem.canWrite (s.readReg64 .x0) 1 = true)
    (codePreserved : ∀ b, HasImage base (s.mem.write8 (s.readReg64 .x0) b)) :
    Retires (program base) 5 (storeSite base (s.readReg64 .x0)) s (iteration base s) := by
  let p := program base
  let s1 := p.evalInst (.cbz .W64 false .x3 20) s
  let s2 := p.evalInst (.addSubImm .W64 .SUB .x3 .x3 8 false) s1
  let s3 := p.evalInst (.dataProc2 .W64 .LSRV .x4 .x1 .x3) s2
  let s4 := p.evalInst (.str .B8 .x4 (.PostIndex .x0 1)) s3
  let s5 := p.evalInst (.b (-16)) s4
  have branch : s1 = s.advancePC := by
    change (if s.readReg64 .x3 == 0 then _ else _) = _
    simp [nonzero]
  have step1 : Step p s s1 := stepAt ⟨1, by decide⟩ loaded running head
  have address1 : s1.pc = base + 8#64 := by
    rw [branch]
    change s.pc + 4#64 = _
    rw [head, BitVec.add_assoc]
    rfl
  have mem1 : s1.mem = s.mem := by rw [branch]; rfl
  have run1 : s1.status = .Running := by rwa [branch]
  have step2 : Step p s1 s2 := stepAt ⟨2, by decide⟩ (mem1.symm ▸ loaded) run1 address1
  have address2 : s2.pc = base + 12#64 := by
    change (p.evalInst (.addSubImm .W64 .SUB .x3 .x3 8 false) s1).pc = _
    rw [eval_decrement]
    change s1.pc + 4#64 = _
    rw [address1, BitVec.add_assoc]
    rfl
  have mem2 : s2.mem = s1.mem := rfl
  have run2 : s2.status = .Running := run1
  have step3 : Step p s2 s3 := stepAt ⟨3, by decide⟩ ((mem2.trans mem1).symm ▸ loaded) run2 address2
  have address3 : s3.pc = base + 16#64 := by
    change s2.pc + 4#64 = _
    rw [address2, BitVec.add_assoc]
    rfl
  have mem3 : s3.mem = s.mem := mem2.trans mem1
  have run3 : s3.status = .Running := run1
  have ptr3 : s3.readReg64 .x0 = s.readReg64 .x0 := by
    change s1.readReg64 .x0 = _
    rw [branch]
    rfl
  have step4 : Step p s3 s4 := stepAt ⟨4, by decide⟩ (mem3.symm ▸ loaded) run3 address3
  have canStore : s3.mem.canWrite (s3.readReg64 .x0) 1 = true := by rwa [mem3, ptr3]
  have stored : s4 = ((s3.setMem (s3.mem.write8 (s3.readReg64 .x0)
      ((s3.readReg64 .x4).truncate 8))).writeReg64 .x0 (s3.readReg64 .x0 + 1)).advancePC :=
    eval_store _ _ canStore
  have address4 : s4.pc = base + 20#64 := by
    rw [stored]
    change s3.pc + 4#64 = _
    rw [address3, BitVec.add_assoc]
    rfl
  have mem4 : s4.mem = s.mem.write8 (s.readReg64 .x0) ((s3.readReg64 .x4).truncate 8) := by
    rw [stored]
    change s3.mem.write8 (s3.readReg64 .x0) _ = _
    rw [mem3, ptr3]
  have run4 : s4.status = .Running := by rw [stored]; exact run3
  have step5 : Step p s4 s5 := stepAt ⟨5, by decide⟩ (mem4.symm ▸ codePreserved _) run4 address4
  have ob0 : observation p s = ⟨base + 4#64, none⟩ := observeAt ⟨1, by decide⟩ loaded head
  have ob1 : observation p s1 = ⟨base + 8#64, none⟩ :=
    observeAt ⟨2, by decide⟩ (mem1.symm ▸ loaded) address1
  have ob2 : observation p s2 = ⟨base + 12#64, none⟩ :=
    observeAt ⟨3, by decide⟩ ((mem2.trans mem1).symm ▸ loaded) address2
  have ob3 : observation p s3 = ⟨base + 16#64, some (s.readReg64 .x0)⟩ := by
    rw [observeAt ⟨4, by decide⟩ (mem3.symm ▸ loaded) address3, ← ptr3]
    rfl
  have ob4 : observation p s4 = ⟨base + 20#64, none⟩ :=
    observeAt ⟨5, by decide⟩ (mem4.symm ▸ codePreserved _) address4
  simpa only [storeSite, ob0, ob1, ob2, ob3, ob4] using
    Retires.step step1 (.step step2 (.step step3 (.step step4 (.step step5 (.refl _)))))

private theorem preserveImage {base pointer : BitVec 64} {m : Memory}
    (loaded : HasImage base m)
    (apart : ∀ j, j < 28 → pointer ≠ base + BitVec.ofNat 64 j)
    (byte : BitVec 8) : HasImage base (m.write8 pointer byte) := by
  intro i
  obtain ⟨align, execute, word⟩ := loaded i
  let address := base + BitVec.ofNat 64 (4 * i.val)
  have apart' (j : Nat) (small : j < 4) : address + BitVec.ofNat 64 j ≠ pointer := by
    unfold address
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    symm
    apply apart
    have bound : i.val < 7 := i.isLt
    omega
  have cell (j : Nat) (small : j < 4) :
      (m.write8 pointer byte).cells (address + BitVec.ofNat 64 j) =
        m.cells (address + BitVec.ofNat 64 j) := by
    simp [Memory.write8, apart' j small]
  have p0 : (m.write8 pointer byte).cells address = m.cells address := by simpa using cell 0 (by decide)
  have p1 := cell 1 (by decide)
  have p2 := cell 2 (by decide)
  have p3 := cell 3 (by decide)
  change address.toNat % 4 = 0 ∧ (m.write8 pointer byte).canExec address 4 = true ∧
    (m.write8 pointer byte).read32 address = Image.arm64[i.val]
  have execSame :
      (m.write8 pointer byte).canExec address 4 = m.canExec address 4 := by
    simp only [Memory.canExec, Memory.allPerm, Memory.perm, BitVec.add_assoc]
    simp only [show 1#64 + 1#64 = 2#64 by decide, show 1#64 + 2#64 = 3#64 by decide]
    rw [p0, p1, p2, p3]
  have wordSame : (m.write8 pointer byte).read32 address = m.read32 address := by
    simp only [Memory.read32, Memory.read8, BitVec.add_zero]
    rw [p0, p1, p2, p3]
  exact ⟨align, execSame.trans execute, wordSame.trans word⟩


/-- Output bytes are writable and separate from all seven
instruction words. Only the byte addresses within the caller's span occur here. -/
def OutputGrant (base pointer : BitVec 64) (m : Memory) (n : Nat) : Prop :=
  ∀ i, i < n →
    let address := pointer + BitVec.ofNat 64 i
    m.canWrite address 1 = true ∧
      ∀ j, j < 28 → address ≠ base + BitVec.ofNat 64 j

private theorem grant_tail {base pointer : BitVec 64} {m : Memory} {n : Nat}
    (bound : n < 8) (grant : OutputGrant base pointer m (n + 1)) (byte : BitVec 8) :
    OutputGrant base (pointer + 1#64) (m.write8 pointer byte) n := by
  intro i valid
  have offset : pointer + 1#64 + BitVec.ofNat 64 i = pointer + BitVec.ofNat 64 (1 + i) := by
    rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
  rw [offset]
  obtain ⟨writable, apart⟩ := grant (1 + i) (by omega)
  have distinct : pointer + BitVec.ofNat 64 (1 + i) ≠ pointer := by
    intro eq
    have zero : BitVec.ofNat 64 (1 + i) = 0#64 := by
      exact (BitVec.add_right_inj pointer).mp (by simpa only [BitVec.add_zero] using eq)
    have asNat := congrArg BitVec.toNat zero
    have small : 1 + i < 2 ^ 64 := by omega
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small] at asNat
    omega
  have same : (m.write8 pointer byte).canWrite (pointer + BitVec.ofNat 64 (1 + i)) 1 =
      m.canWrite (pointer + BitVec.ofNat 64 (1 + i)) 1 := by
    simp [Memory.canWrite, Memory.allPerm, Memory.perm, Memory.write8, distinct]
  exact ⟨same.trans writable, apart⟩

private theorem fetchedLoop {base : BitVec 64} {s : State} {n : Nat}
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 4#64) (counter : s.readReg64 .x3 = bitCount n)
    (bound : n ≤ 8) (grant : OutputGrant base (s.readReg64 .x0) s.mem n) :
    Retires (program base) (5 * n + 2) (loopTrace base n (s.readReg64 .x0)) s (executeLoop base n s) := by
  induction n generalizing s with
  | zero => exact ret_path loaded running pc counter
  | succ n ih =>
    have small : n < 8 := by omega
    have nonzero : s.readReg64 .x3 ≠ 0#64 := by
      rw [counter]
      exact fun zero => (Nat.succ_ne_zero _) ((count_zero_iff _ bound).mp zero)
    obtain ⟨writable, apart⟩ := grant 0 (by omega)
    have writableBase : s.mem.canWrite (s.readReg64 .x0) 1 = true := by simpa using writable
    have apartBase : ∀ j, j < 28 → s.readReg64 .x0 ≠ base + BitVec.ofNat 64 j := by
      simpa using apart
    have first := iteration_path loaded running pc nonzero writableBase
      (preserveImage loaded apartBase)
    obtain ⟨memory, pointer, _, count, _, nextPC, _, nextStatus⟩ :=
      iteration_effect base s n small counter writableBase
    have nextLoaded : HasImage base (iteration base s).mem := by
      rw [memory]
      exact preserveImage loaded apartBase _
    have nextGrant : OutputGrant base ((iteration base s).readReg64 .x0) (iteration base s).mem n := by
      rw [pointer, memory]
      exact grant_tail small grant _
    have rest := ih nextLoaded (nextStatus.trans running) (nextPC.trans pc) count (by omega) nextGrant
    have steps : 5 * (n + 1) + 2 = (5 * n + 2) + 5 := by omega
    rw [steps]
    rw [pointer] at rest
    exact first.append rest

/-- Fetched machine replay with one initial instruction, five per written byte,
and a final branch and return. -/
theorem fetchedCall {base : BitVec 64} {s : State}
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base) (bound : (s.readReg64 .x2).toNat ≤ 8)
    (grant : OutputGrant base (s.readReg64 .x0) s.mem (s.readReg64 .x2).toNat) :
    Retires (program base) (5 * (s.readReg64 .x2).toNat + 3)
      (publicTrace base (s.readReg64 .x0) (s.readReg64 .x2).toNat) s (executeCall base s) := by
  let next := (program base).evalInst (.bitfield .W64 .UBFM .x3 .x2 61 60) s
  have first : Step (program base) s next := by
    apply stepAt ⟨0, by decide⟩ loaded running
    simpa using pc
  have nextPC : next.pc = base + 4#64 := by
    change s.pc + 4#64 = _
    rw [pc]
  have counter : next.readReg64 .x3 = bitCount (s.readReg64 .x2).toNat := by
    change ((program base).evalInst (.bitfield .W64 .UBFM .x3 .x2 61 60) s).readReg64 .x3 = _
    rw [eval_initial]
    rfl
  have init : observation (program base) s = ⟨base, none⟩ := by
    have atZero := observeAt ⟨0, by decide⟩ loaded (by simpa using pc)
    simpa using atZero
  simpa only [init, publicTrace] using
    Retires.step first (fetchedLoop loaded running nextPC counter bound grant)


private theorem grant_writable {base pointer : BitVec 64} {m : Memory} {n : Nat}
    (grant : OutputGrant base pointer m n) : m.canWrite pointer n = true := by
  induction n generalizing pointer with
  | zero => rfl
  | succ n ih =>
    have tail : OutputGrant base (pointer + 1#64) m n := by
      intro i valid
      rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      exact grant (1 + i) (by omega)
    have head : m.canWrite pointer 1 = true := by simpa using (grant 0 (by omega)).1
    exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp head).1, ih tail⟩

/-- The fetched execution writes the reference bytes, preserves the remaining
memory cells, returns through LR with the original SP, and takes at most 43
machine instructions on the documented input domain. -/
theorem fetchedCall_effect {base : BitVec 64} {s : State}
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base) (bound : (s.readReg64 .x2).toNat ≤ 8)
    (grant : OutputGrant base (s.readReg64 .x0) s.mem (s.readReg64 .x2).toNat) :
    let n := (s.readReg64 .x2).toNat
    ∃ t, Retires (program base) (5 * n + 3) (publicTrace base (s.readReg64 .x0) n) s t ∧ 5 * n + 3 ≤ 43 ∧
      t.mem = s.mem.writeBytes (s.readReg64 .x0) (encode (s.readReg64 .x1) n) ∧
      t.pc = s.readReg64 .lr ∧ t.sp = s.sp ∧ t.status = .Running ∧
      (∀ a, (∀ i, i < n → a ≠ s.readReg64 .x0 + BitVec.ofNat 64 i) →
        t.mem.cells a = s.mem.cells a) := by
  obtain ⟨memory, returns, stack, status, frame⟩ := executeCall_effect base s bound (grant_writable grant)
  exact ⟨executeCall base s, fetchedCall loaded running pc bound grant, by omega,
    memory, returns, stack, status.trans running, frame⟩

end Discv5.StoreBE.ARM64

namespace Discv5.StoreBE.ARM64

open Arm64

/-- The state outside the three writable integer registers, memory and
instruction pointer. It includes both the full remaining architectural state
and the modeled environment state. -/
def keptState (s : State) : State :=
  { s with pc := 0, mem := Memory.empty, regs := ⟨fun i =>
      if i = 0#5 ∨ i = 3#5 ∨ i = 4#5 then 0 else s.regs.read i⟩ }

@[simp] private theorem kept_pc (s : State) (pc : BitVec 64) :
    keptState (s.setPC pc) = keptState s := rfl

@[simp] private theorem kept_advance (s : State) : keptState s.advancePC = keptState s := rfl

@[simp] private theorem kept_memory (s : State) (m : Memory) :
    keptState (s.setMem m) = keptState s := rfl

private theorem kept_register (s : State) (r : BitVec 5) (value : BitVec 64)
    (volatile : r = 0#5 ∨ r = 3#5 ∨ r = 4#5) :
    keptState (s.writeReg64 (.gpr r) value) = keptState s := by
  have file : (fun i : BitVec 5 => if i = 0#5 ∨ i = 3#5 ∨ i = 4#5 then 0 else
      (s.writeReg64 (.gpr r) value).regs.read i) =
      (fun i : BitVec 5 => if i = 0#5 ∨ i = 3#5 ∨ i = 4#5 then 0 else s.regs.read i) := by
    funext i
    by_cases ignored : i = 0#5 ∨ i = 3#5 ∨ i = 4#5
    · simp [ignored]
    · have different : i ≠ r := fun eq => ignored (eq.symm ▸ volatile)
      by_cases z : r = 31#5 <;>
        simp [ignored, State.writeReg64, RegFile.read, RegFile.write, different, z]
  unfold keptState
  rw [file]
  rfl

@[simp] private theorem kept_x0 (s : State) (value : BitVec 64) :
    keptState (s.writeReg64 .x0 value) = keptState s :=
  kept_register _ _ _ (Or.inl rfl)

@[simp] private theorem kept_x3 (s : State) (value : BitVec 64) :
    keptState (s.writeReg64 .x3 value) = keptState s :=
  kept_register _ _ _ (Or.inr (Or.inl rfl))

@[simp] private theorem kept_x4 (s : State) (value : BitVec 64) :
    keptState (s.writeReg64 .x4 value) = keptState s :=
  kept_register _ _ _ (Or.inr (Or.inr rfl))

private theorem iteration_keeps (base : BitVec 64) (s : State)
    (nonzero : s.readReg64 .x3 ≠ 0#64)
    (writable : s.mem.canWrite (s.readReg64 .x0) 1 = true) :
    keptState (iteration base s) = keptState s := by
  let p := program base
  let s1 := p.evalInst (.cbz .W64 false .x3 20) s
  let s2 := p.evalInst (.addSubImm .W64 .SUB .x3 .x3 8 false) s1
  let s3 := p.evalInst (.dataProc2 .W64 .LSRV .x4 .x1 .x3) s2
  let s4 := p.evalInst (.str .B8 .x4 (.PostIndex .x0 1)) s3
  let s5 := p.evalInst (.b (-16)) s4
  have branch : s1 = s.advancePC := by
    change (if s.readReg64 .x3 == 0 then _ else _) = _
    simp [nonzero]
  have first : keptState s1 = keptState s := by rw [branch, kept_advance]
  have second : keptState s2 = keptState s1 := by
    change keptState (p.evalInst (.addSubImm .W64 .SUB .x3 .x3 8 false) s1) = _
    rw [eval_decrement, kept_advance, kept_x3]
  have third : keptState s3 = keptState s2 := by
    change keptState (p.evalInst (.dataProc2 .W64 .LSRV .x4 .x1 .x3) s2) = _
    rw [eval_shift, kept_advance, kept_x4]
  have permission : s3.mem.canWrite (s3.readReg64 .x0) 1 = true := by
    change s1.mem.canWrite (s1.readReg64 .x0) 1 = true
    rw [branch]
    exact writable
  have fourth : keptState s4 = keptState s3 := by
    change keptState (p.evalInst (.str .B8 .x4 (.PostIndex .x0 1)) s3) = _
    rw [eval_store _ _ permission, kept_advance, kept_x0, kept_memory]
  have fifth : keptState s5 = keptState s4 := kept_pc s4 _
  exact fifth.trans (fourth.trans (third.trans (second.trans first)))

private theorem loop_keeps {base : BitVec 64} {s : State} {n : Nat}
    (counter : s.readReg64 .x3 = bitCount n) (bound : n ≤ 8)
    (grant : OutputGrant base (s.readReg64 .x0) s.mem n) :
    keptState (executeLoop base n s) = keptState s := by
  induction n generalizing s with
  | zero =>
    have exhausted : s.readReg64 .x3 = 0#64 := counter
    simp [executeLoop, Program.evalInst, execInstWithSvc, State.readReg, exhausted]
  | succ n ih =>
    have small : n < 8 := by omega
    have nonzero : s.readReg64 .x3 ≠ 0#64 := by
      rw [counter]
      exact fun zero => (Nat.succ_ne_zero _) ((count_zero_iff _ bound).mp zero)
    have writable : s.mem.canWrite (s.readReg64 .x0) 1 = true := by
      simpa using (grant 0 (by omega)).1
    obtain ⟨memory, pointer, _, count, _⟩ := iteration_effect base s n small counter writable
    have nextGrant : OutputGrant base ((iteration base s).readReg64 .x0) (iteration base s).mem n := by
      rw [pointer, memory]
      exact grant_tail small grant _
    exact (ih count (by omega) nextGrant).trans (iteration_keeps base s nonzero writable)

theorem executeCall_keeps {base : BitVec 64} {s : State}
    (bound : (s.readReg64 .x2).toNat ≤ 8)
    (grant : OutputGrant base (s.readReg64 .x0) s.mem (s.readReg64 .x2).toNat) :
    keptState (executeCall base s) = keptState s := by
  unfold executeCall
  rw [eval_initial]
  have keep := loop_keeps (base := base)
    (s := (s.writeReg64 .x3 (bitCount (s.readReg64 .x2).toNat)).advancePC)
    (by rfl) bound grant
  exact keep.trans (by simp)

theorem kept_gpr {s t : State} (h : keptState t = keptState s)
    (i : BitVec 5) (saved : ¬(i = 0#5 ∨ i = 3#5 ∨ i = 4#5)) :
    t.readReg64 (.gpr i) = s.readReg64 (.gpr i) := by
  have v := congrArg (fun state : State => state.regs.read i) h
  simp [keptState, RegFile.read, saved] at v
  simp [State.readReg64, RegFile.read, v]

/-- The observed fetched call preserves all grouped machine and environment
state except the three explicitly written registers, memory, and PC. -/
theorem fetchedCall_keeps {base : BitVec 64} {s : State}
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = base) (bound : (s.readReg64 .x2).toNat ≤ 8)
    (grant : OutputGrant base (s.readReg64 .x0) s.mem (s.readReg64 .x2).toNat) :
    let n := (s.readReg64 .x2).toNat
    ∃ t, Retires (program base) (5 * n + 3) (publicTrace base (s.readReg64 .x0) n) s t ∧
      keptState t = keptState s :=
  ⟨executeCall base s, fetchedCall loaded running pc bound grant, executeCall_keeps bound grant⟩

end Discv5.StoreBE.ARM64
