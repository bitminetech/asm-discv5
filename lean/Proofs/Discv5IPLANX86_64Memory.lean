import Proofs.Discv5IPLANX86_64Steps

namespace Discv5.IPLAN.X86_64

open X86

private theorem decodedMember {bytes : List UInt8} {inst : Instr} (h : decode bytes = some inst)
    (offset : Nat) (inside : offset ∈ offsets) (pinned : bytes = Image.x86_64.drop offset) :
    inst ∈ instructions := by
  subst bytes
  have member : some inst ∈ offsets.map (fun i => decode (Image.x86_64.drop i)) :=
    List.mem_map.mpr ⟨offset, inside, h⟩
  rw [decodedImage] at member
  obtain ⟨original, listed, same⟩ := List.mem_map.mp member
  exact Option.some.inj same ▸ listed

theorem fetch_member {base : Val} {s : Cpu} {inst : Instr}
    (loaded : ImageLoaded base s.mem) (h : fetch base s = some inst) :
    inst ∈ instructions := by
  by_cases inside : (s.rip - base).toNat ∈ offsets
  · have equals : fetch base s = decode (Image.x86_64.drop (s.rip - base).toNat) := by
      unfold fetch
      rw [if_pos inside, loaded]
    rw [equals] at h
    exact decodedMember h (s.rip - base).toNat inside rfl
  · have impossible : fetch base s = none := by
      unfold fetch
      rw [if_neg inside]
    rw [impossible] at h
    have mismatch : (none : Option Instr) ≠ some inst := by simp
    exact (mismatch h).elim

theorem readN_eq {m m' : Mem} (p : Val) (n : Nat)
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

private theorem observed_same (s : Cpu) (m : Mem) (i : Instr) :
    observe {s with mem := m} i = observe s i := by
  unfold observe
  split <;> rfl

private theorem patched_image (base a : Val) (m : Mem) (b : BitVec 8)
    (separate : ∀ i, i < Image.x86_64.length → base + BitVec.ofNat 64 i ≠ a) :
    memoryImage base (m.write a b) = memoryImage base m := by
  unfold memoryImage
  apply List.map_congr_left
  intro i inside
  rw [Mem.read_write_ne _ _ _ _ (separate i (List.mem_range.mp inside))]

def SameRead (s : Cpu) (m : Mem) (i : Instr) : Prop :=
  ∀ p n, (observe s i).read = some (p, n) →
    ∀ k, k < n → m.read (p + BitVec.ofNat 64 k) = s.mem.read (p + BitVec.ofNat 64 k)

private theorem immediateRead {s : Cpu} {m : Mem} {i : Instr} (h : SameRead s m i)
    {p : Val} {n : Nat} (read : (observe s i).read = some (p, n)) :
    m.readN p n = s.mem.readN p n :=
  readN_eq p n (h p n read)

set_option maxRecDepth 4096 in
theorem instructions_readOnly {i : Instr} (listed : i ∈ instructions) : ReadOnly i := by
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals constructor

set_option linter.unusedSimpArgs false in
theorem ReadOnly.memEffect {i : Instr} {s : Cpu} (ordinary : ReadOnly i) :
    (step i s).mem = s.mem := by
  cases ordinary
  all_goals
    simp only [step, Op.lockIllegal, Op.anyLocked, Op.lockable, Cpu.setReg, Cpu.setRipChecked, Cpu.setRip, Cpu.setFlags,
      Cpu.readOperand, Cpu.writeOperand, Cpu.undefBit, Cpu.readMem, Cpu.halt, wellFormed2,
      Operand.isMem, Operand.locked, Bool.false_and, Bool.not_false, Bool.false_or]
    split <;> try rfl
    repeat' first | rfl | split

set_option linter.unusedSimpArgs false in
theorem ReadOnly.replaceMemory {i : Instr} {s : Cpu} {m : Mem}
    (ordinary : ReadOnly i) (reads : SameRead s m i) :
    step i {s with mem := m} = {step i s with mem := m} := by
  cases ordinary
  case word r ea n =>
    have value : m.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 n)) =
        s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 n)) :=
      immediateRead reads rfl
    simp only [step, Cpu.stopped, Op.lockIllegal, Op.anyLocked, Op.lockable, Operand.locked,
      Cpu.setReg, Cpu.setRipChecked, Cpu.setRip, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.halt, wellFormed2, Operand.isMem,
      Bool.false_and, Bool.false_or, Bool.not_false, Ea.addr, Ea.offset, Cpu.segBase]
    simp only [Ea.addr, Ea.offset, Cpu.segBase] at value
    rw [value]
    repeat' first | rfl | split
  case octet r ea n =>
    have value : m.readSize .b (ea.addr s (s.rip + BitVec.ofNat 64 n)) =
        s.mem.readSize .b (ea.addr s (s.rip + BitVec.ofNat 64 n)) :=
      immediateRead reads rfl
    simp only [step, Cpu.stopped, Op.lockIllegal, Op.anyLocked, Op.lockable, Operand.locked,
      Cpu.setReg, Cpu.setRipChecked, Cpu.setRip, Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Cpu.halt, wellFormed2, Operand.isMem,
      Bool.false_and, Bool.false_or, Bool.not_false, Ea.addr, Ea.offset, Cpu.segBase]
    simp only [Ea.addr, Ea.offset, Cpu.segBase] at value
    rw [value]
    repeat' first | rfl | split
  case compare ea v n =>
    have value : m.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 n)) =
        s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 n)) :=
      immediateRead reads rfl
    simp only [step, Cpu.stopped, Op.lockIllegal, Op.anyLocked, Op.lockable, Operand.locked,
      Cpu.setReg, Cpu.setRipChecked, Cpu.setRip, Cpu.setFlags, Cpu.readOperand, Cpu.writeOperand, Cpu.halt, Cpu.readMem,
      wellFormed2, Operand.isMem, Bool.false_and, Bool.false_or, Bool.not_false, Ea.addr, Ea.offset, Cpu.segBase]
    simp only [Ea.addr, Ea.offset, Cpu.segBase] at value
    rw [value]
    repeat' first | rfl | split
  case ret n =>
    have value : m.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := immediateRead reads rfl
    simp only [step, Cpu.stopped, Op.lockIllegal, Op.anyLocked, Op.lockable, Cpu.readMem,
      Cpu.setReg, Cpu.halt, Regs.get, Bool.false_and]
    rw [value]
    repeat' first | rfl | split
  all_goals
    simp only [step, Cpu.stopped, Op.lockIllegal, Op.anyLocked, Op.lockable, Cpu.setReg, Cpu.setRipChecked, Cpu.setRip,
      Cpu.setFlags, Cpu.readOperand, Cpu.writeOperand, Cpu.undefBit, Cpu.halt, wellFormed2,
      Operand.isMem, Operand.locked, Bool.false_and, Bool.not_false, Bool.false_or, Ea.addr, Ea.offset, Cpu.segBase]
    repeat' first | rfl | split

theorem Replay.memEffect {base stop : Val} {s t : Cpu} {trace : List Observation}
    (replay : Replay base stop s trace t) (loaded : ImageLoaded base s.mem) : t.mem = s.mem := by
  induction replay with
  | done => rfl
  | @next state _ _ _ _ _ fetched _ ih =>
    have mem := (instructions_readOnly (fetch_member loaded fetched)).memEffect (s := state)
    exact (ih (mem.symm ▸ loaded)).trans mem

def OutsideRead (a : Val) (event : Observation) : Prop :=
  ∀ p n, event.read = some (p, n) → ∀ i, i < n → p + BitVec.ofNat 64 i ≠ a

/-- A peer updating an ordinary byte disjoint from the code and the suffix's
observable reads can run at the cut. Every suffix transition is reproduced,
and the final memory differs by exactly that patch. -/
theorem Replay.peer {base stop : Val} {s t : Cpu} {trace : List Observation}
    (replay : Replay base stop s trace t) (loaded : ImageLoaded base s.mem) (a : Val) (b : BitVec 8)
    (code : ∀ i, i < Image.x86_64.length → base + BitVec.ofNat 64 i ≠ a)
    (reads : ∀ obs ∈ trace, OutsideRead a obs) :
    Replay base stop {s with mem := s.mem.write a b} trace {t with mem := t.mem.write a b} := by
  induction replay with
  | done => exact .done _
  | @next s t inst tail live before fetched rest ih =>
    have readOnly := instructions_readOnly (fetch_member loaded fetched)
    have agrees : SameRead s (s.mem.write a b) inst := by
      intro p n actual k bound
      exact Mem.read_write_ne _ _ _ _ (reads _ (by simp) p n actual k bound)
    have fetchSame : fetch base {s with mem := s.mem.write a b} = fetch base s := by
      unfold fetch
      rw [patched_image _ _ _ _ code]
    have stable := readOnly.memEffect (s := s)
    have successor := readOnly.replaceMemory agrees
    have next := ih (stable.symm ▸ loaded) (fun e member => reads e (by simp [member]))
    rw [stable, ← successor] at next
    simpa only [observed_same] using
      (Replay.next live before (fetchSame.trans fetched) next :
        Replay base stop {s with mem := s.mem.write a b} _ _)

end Discv5.IPLAN.X86_64
