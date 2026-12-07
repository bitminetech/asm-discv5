import Models.Discv5StoreBEARM64
import Proofs.Discv5StoreBE
import Std.Tactic.BVDecide

namespace Discv5.StoreBE.ARM64

open Arm64

def program (base : BitVec 64) : Program :=
  Program.ofWords base Image.arm64 [] noSyscalls

/-- The loader provides executable, aligned words in target memory. -/
def HasImage (base : BitVec 64) (memory : Memory) : Prop :=
  ∀ i : Fin Image.arm64.length,
    let address := base + BitVec.ofNat 64 (4 * i.val)
    address.toNat % 4 = 0 ∧ memory.canExec address 4 = true ∧
    memory.read32 address = Image.arm64[i.val]

theorem fetch_instruction {base : BitVec 64} {memory : Memory}
    (loaded : HasImage base memory) (i : Fin Image.arm64.length) :
    (program base).fetchMem memory (base + BitVec.ofNat 64 (4 * i.val)) =
      some (instructions[i.val]'(by exact i.isLt)) := by
  obtain ⟨aligned, executable, word⟩ := loaded i
  have decodes : decode Image.arm64[i.val] = some (instructions[i.val]'(by exact i.isLt)) := by
    have atSite := congrArg (fun list : List (Option Instr) => list[i.val]?) image_decode
    dsimp only at atSite
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem i.isLt,
      List.getElem?_eq_getElem (show i.val < instructions.length from i.isLt)] at atSite
    exact Option.some.inj atSite
  unfold Program.fetchMem
  change (if false then none else if _ then none else if !_ then none else _) = _
  simp only [Bool.false_eq_true, if_false, aligned, executable, Bool.not_true, word, decodes]
  rfl

theorem eval_initial (base : BitVec 64) (s : State) :
    (program base).evalInst (.bitfield .W64 .UBFM .x3 .x2 61 60) s =
      (s.writeReg64 .x3 (bitCount (s.readReg64 .x2).toNat)).advancePC := by
  change (s.writeReg64 .x3 (s.readReg64 .x2 <<< 3)).advancePC = _
  rw [initial_count]

theorem eval_decrement (base : BitVec 64) (s : State) :
    (program base).evalInst (.addSubImm .W64 .SUB .x3 .x3 8 false) s =
      (s.writeReg64 .x3 (s.readReg64 .x3 - 8)).advancePC := by
  have sub (x : BitVec 64) :
      (1#65 + ((~~~(8#64)).zeroExtend 65 + x.zeroExtend 65)).truncate 64 = x - 8 := by
    bv_decide
  change (s.writeReg64 .x3
    ((1#65 + ((~~~(8#64)).zeroExtend 65 + (s.readReg64 .x3).zeroExtend 65)).truncate 64)).advancePC = _
  rw [sub]

theorem eval_shift (base : BitVec 64) (s : State) :
    (program base).evalInst (.dataProc2 .W64 .LSRV .x4 .x1 .x3) s =
      (s.writeReg64 .x4 (s.readReg64 .x1 >>> ((s.readReg64 .x3).toNat % 64))).advancePC :=
  rfl

theorem eval_store (base : BitVec 64) (s : State)
    (writable : s.mem.canWrite (s.readReg64 .x0) 1 = true) :
    (program base).evalInst (.str .B8 .x4 (.PostIndex .x0 1)) s =
      ((s.setMem (s.mem.write8 (s.readReg64 .x0) ((s.readReg64 .x4).truncate 8))).writeReg64
        .x0 (s.readReg64 .x0 + 1)).advancePC := by
  change (if !s.mem.canWrite (s.readReg64 .x0) 1 then _ else _) = _
  rw [writable]
  rfl


/-- The decoded instructions used at a nonzero loop head, including both branches. -/
def iteration (base : BitVec 64) (s : State) : State :=
  [.cbz .W64 false .x3 20, .addSubImm .W64 .SUB .x3 .x3 8 false,
   .dataProc2 .W64 .LSRV .x4 .x1 .x3, .str .B8 .x4 (.PostIndex .x0 1), .b (-16)].foldl
    (fun state instruction => (program base).evalInst instruction state) s

theorem iteration_effect (base : BitVec 64) (s : State) (remaining : Nat)
    (bound : remaining < 8)
    (counter : s.readReg64 .x3 = bitCount (remaining + 1))
    (writable : s.mem.canWrite (s.readReg64 .x0) 1 = true) :
    let t := iteration base s
    t.mem = s.mem.write8 (s.readReg64 .x0) (byteAt (s.readReg64 .x1) remaining) ∧
    t.readReg64 .x0 = s.readReg64 .x0 + 1 ∧
    t.readReg64 .x1 = s.readReg64 .x1 ∧
    t.readReg64 .x3 = bitCount remaining ∧
    t.readReg64 .lr = s.readReg64 .lr ∧
    t.pc = s.pc ∧ t.sp = s.sp ∧ t.status = s.status := by
  have nonzero : s.readReg64 .x3 ≠ 0 := by
    rw [counter]
    exact fun zero => (Nat.succ_ne_zero _) ((count_zero_iff _ (by omega)).mp zero)
  have skip : (program base).evalInst (.cbz .W64 false .x3 20) s = s.advancePC := by
    change (if s.readReg64 .x3 == 0 then _ else _) = _
    simp [show s.readReg64 .x3 ≠ 0#64 from nonzero]
  unfold iteration
  simp only [List.foldl_cons, List.foldl_nil]
  rw [skip, eval_decrement, eval_shift, eval_store]
  · have retPC (pc : BitVec 64) : pc + 4 + 4 + 4 + 4 + (-16) = pc := by bv_decide
    simp only [Program.evalInst, execInstWithSvc, State.readReg64, State.writeReg64,
      State.setMem, State.advancePC, State.setPC, RegFile.read, RegFile.write]
    simp only [show (0#5 == 31#5) = false by decide, show (1#5 == 31#5) = false by decide,
      show (3#5 == 31#5) = false by decide, show (4#5 == 31#5) = false by decide,
      show (30#5 == 31#5) = false by decide, Bool.false_eq_true, if_false]
    simp only [show (0#5 : BitVec 5) ≠ 3#5 by decide, show (0#5 : BitVec 5) ≠ 4#5 by decide,
      show (1#5 : BitVec 5) ≠ 0#5 by decide, show (1#5 : BitVec 5) ≠ 3#5 by decide,
      show (1#5 : BitVec 5) ≠ 4#5 by decide, show (3#5 : BitVec 5) ≠ 0#5 by decide,
      show (3#5 : BitVec 5) ≠ 4#5 by decide, show (30#5 : BitVec 5) ≠ 0#5 by decide,
      show (30#5 : BitVec 5) ≠ 3#5 by decide, show (30#5 : BitVec 5) ≠ 4#5 by decide,
      if_false, if_true]
    change s.regs.regs 3#5 = _ at counter
    rw [counter, decrement_count, shifted_byte _ _ bound]
    simp
    exact retPC s.pc
  · exact writable


/-- Decoded instruction execution from the loop head through the return. -/
def executeLoop (base : BitVec 64) : Nat → State → State
  | 0, s => (program base).evalInst (.ret .lr)
      ((program base).evalInst (.cbz .W64 false .x3 20) s)
  | n + 1, s => executeLoop base n (iteration base s)

private theorem writable_tail_of_write (m : Memory) (p : BitVec 64) (b : BitVec 8) (n : Nat)
    (writable : m.canWrite p (n + 1) = true) :
    (m.write8 p b).canWrite (p + 1) n = true := by
  have perm (q : BitVec 64) : (m.write8 p b).perm q = m.perm q := by
    by_cases eq : q = p
    · subst q
      simp only [Memory.perm, Memory.write8, Memory.rawPerm]
      cases m.cells p with
      | none => rfl
      | some cell =>
        obtain ⟨permission, byte⟩ := cell
        cases permission <;> rfl
    · simp [Memory.perm, Memory.rawPerm, Memory.write8, eq]
  have preserves (q : BitVec 64) (k : Nat) :
      (m.write8 p b).canWrite q k = m.canWrite q k := by
    induction k generalizing q with
    | zero => rfl
    | succ k ih =>
      unfold Memory.canWrite at ih ⊢
      simp only [Memory.allPerm, perm, ih]
  have rest : m.canWrite (p + 1) n = true := by
    exact (Bool.and_eq_true_iff.mp writable).2
  exact (preserves _ _).trans rest

theorem executeLoop_effect (base : BitVec 64) (s : State) (n : Nat)
    (bound : n ≤ 8) (counter : s.readReg64 .x3 = bitCount n)
    (writable : s.mem.canWrite (s.readReg64 .x0) n = true) :
    let final := executeLoop base n s
    final.mem = s.mem.writeBytes (s.readReg64 .x0) (encode (s.readReg64 .x1) n) ∧
    final.pc = s.readReg64 .lr ∧ final.sp = s.sp ∧ final.status = s.status := by
  induction n generalizing s with
  | zero =>
    have zero : s.readReg64 .x3 = 0#64 := counter
    simp only [executeLoop, Program.evalInst, execInstWithSvc, State.readReg, zero, BEq.refl,
      State.setPC, encode, Memory.writeBytes]
    exact ⟨rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    have head : s.mem.canWrite (s.readReg64 .x0) 1 = true := by
      exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp writable).1, rfl⟩
    obtain ⟨mem, ptr, value, count, link, _, sp, status⟩ := iteration_effect base s n (by omega) counter head
    have tail : (iteration base s).mem.canWrite ((iteration base s).readReg64 .x0) n = true := by
      rw [mem, ptr]
      exact writable_tail_of_write _ _ _ _ writable
    obtain ⟨finalMem, finalPC, finalSP, finalStatus⟩ := ih (iteration base s) (by omega) count tail
    simp only [executeLoop, finalMem, finalPC, finalSP, finalStatus, value, mem, ptr, link, sp,
      status, encode, Memory.writeBytes, and_self]
    simp


/-- Composition of the decoded entry instruction, loop body, and return. -/
def executeCall (base : BitVec 64) (s : State) : State :=
  executeLoop base (s.readReg64 .x2).toNat
    ((program base).evalInst (.bitfield .W64 .UBFM .x3 .x2 61 60) s)

private theorem writeBytes_outside (m : Memory) (p a : BitVec 64) (bytes : List (BitVec 8))
    (outside : ∀ i, i < bytes.length → a ≠ p + BitVec.ofNat 64 i) :
    (m.writeBytes p bytes).cells a = m.cells a := by
  induction bytes generalizing m p with
  | nil => rfl
  | cons b rest ih =>
    have head : a ≠ p := by simpa using outside 0 (by simp)
    have tail (i : Nat) (valid : i < rest.length) : a ≠ p + 1 + BitVec.ofNat 64 i := by
      rw [BitVec.add_assoc, show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      exact outside (1 + i) (by simp; omega)
    rw [Memory.writeBytes, ih (m.write8 p b) (p + 1#64) tail]
    simp [Memory.write8, head]

theorem executeCall_effect (base : BitVec 64) (s : State)
    (bound : (s.readReg64 .x2).toNat ≤ 8)
    (writable : s.mem.canWrite (s.readReg64 .x0) (s.readReg64 .x2).toNat = true) :
    let n := (s.readReg64 .x2).toNat
    let final := executeCall base s
    final.mem = s.mem.writeBytes (s.readReg64 .x0) (encode (s.readReg64 .x1) n) ∧
    final.pc = s.readReg64 .lr ∧ final.sp = s.sp ∧ final.status = s.status ∧
    (∀ a, (∀ i, i < n → a ≠ s.readReg64 .x0 + BitVec.ofNat 64 i) →
      final.mem.cells a = s.mem.cells a) := by
  let initial := (s.writeReg64 .x3 (bitCount (s.readReg64 .x2).toNat)).advancePC
  change (executeCall base s).mem = _ ∧ _
  unfold executeCall
  rw [eval_initial]
  have count : initial.readReg64 .x3 = bitCount (s.readReg64 .x2).toNat := rfl
  have ptr : initial.readReg64 .x0 = s.readReg64 .x0 := rfl
  have value : initial.readReg64 .x1 = s.readReg64 .x1 := rfl
  obtain ⟨mem, pc, sp, status⟩ := executeLoop_effect base initial _ bound count writable
  refine ⟨mem, pc, sp, status, ?_⟩
  intro a outside
  rw [mem, ptr, value]
  exact writeBytes_outside _ _ _ _ (by simpa using outside)

end Discv5.StoreBE.ARM64
