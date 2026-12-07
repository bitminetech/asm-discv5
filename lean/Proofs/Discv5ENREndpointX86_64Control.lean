import Proofs.Discv5ENREndpointX86_64Transfer
import Proofs.Discv5IPLANX86_64Steps

namespace Discv5.ENREndpoint.X86_64

open X86

theorem truncQ (v : Val) : Value.trunc .q v = v := by
  change v &&& BitVec.allOnes 64 = v
  exact BitVec.and_allOnes

theorem nextSite (base : Val) (i j : Site) (delta : Nat)
    (h : offsets[i.val]! + delta = offsets[j.val]!) :
    sitePC base i + BitVec.ofNat 64 delta = sitePC base j := by
  unfold sitePC
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, h]

theorem jumpAt {g : Grants} {s t : Cpu} (entry : Entry g s) (stable : Stable s t)
    (i j : Site) (len offset : Nat) (condition : Cc) (taken : Bool)
    (encoding : instructionAt i = ⟨.jcc condition (BitVec.ofNat 64 offset), len⟩)
    (pc : t.rip = sitePC s.rip i) (chooses : condition.eval t.flags = taken)
    (next : offsets[i.val]! + len + (if taken then offset else 0) = offsets[j.val]!) :
    let u := {t with rip := sitePC s.rip j}
    Segment s t u [i] ∧ Stable s u ∧ u.rip = sitePC s.rip j := by
  have effect : step (instructionAt i) t = {t with rip := sitePC s.rip j} := by
    have allow (branch : condition.eval t.flags = true) :
        canonical (t.rip + BitVec.ofNat 64 len + BitVec.ofNat 64 offset) = true := by
      have yes : taken = true := chooses.symm.trans branch
      have branchNext : offsets[i.val]! + (len + offset) = offsets[j.val]! := by simpa [yes, Nat.add_assoc] using next
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add, nextSite s.rip i j _ branchNext]
      exact siteCanonical entry j
    rw [encoding, step_jcc _ _ (stable.running entry) allow, chooses]
    cases taken
    · change {t with rip := t.rip + BitVec.ofNat 64 len} = _
      rw [pc, nextSite s.rip i j len (by simpa [Nat.add_assoc] using next)]
    · change {t with rip := t.rip + BitVec.ofNat 64 len + BitVec.ofNat 64 offset} = _
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add, nextSite s.rip i j _ (by simpa [Nat.add_assoc] using next)]
  exact ⟨oneSite entry stable i pc (observation_fixed stable i pc) effect,
    ⟨stable.frame, stable.kept, stable.stack⟩, rfl⟩

def xorState (s : Cpu) (pc : Val) : Cpu :=
  { s with
    regs := s.regs.set .rax 0
    flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags
    oracle := {s.oracle with cursor := s.oracle.cursor + 1}
    rip := pc }

theorem xorAt {g : Grants} {s t : Cpu} (entry : Entry g s) (stable : Stable s t) (i j : Site)
    (encoding : instructionAt i = ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩)
    (pc : t.rip = sitePC s.rip i) (next : offsets[i.val]! + 2 = offsets[j.val]!) :
    let u := xorState t (sitePC s.rip j)
    Segment s t u [i] ∧ Stable s u ∧ u.rip = sitePC s.rip j ∧ u.regs.rax = 0 := by
  have effect : step (instructionAt i) t = xorState t (sitePC s.rip j) := by
    rw [encoding, step_xor_reg_reg .d .rax .rax (stable.running entry), pc, nextSite s.rip i j 2 next]
    simp [xorState, Value.trunc, Value.writeView]
  exact ⟨oneSite entry stable i pc (observation_fixed stable i pc) effect,
    ⟨stable.frame, stable.kept, stable.stack⟩, rfl, rfl⟩

theorem retAt {g : Grants} {s t : Cpu} (entry : Entry g s) (stable : Stable s t) (i : Site)
    (encoding : instructionAt i = ⟨.ret, 1⟩) (pc : t.rip = sitePC s.rip i) :
    Segment s t (returned s t) [i] :=
  oneSite entry stable i pc (observation_fixed stable i pc) (by rw [encoding, return_effect entry stable])

theorem linearAt {g : Grants} {s t u : Cpu} (entry : Entry g s) (stable : Stable s t) (i : Site)
    (pc : t.rip = sitePC s.rip i) (effect : step (instructionAt i) t = u)
    (mem : u.mem = t.mem) (keep : kept u = kept t) (stack : u.regs.rsp = t.regs.rsp) :
    Segment s t u [i] ∧ Stable s u :=
  ⟨oneSite entry stable i pc (observation_fixed stable i pc) effect,
    ⟨mem.symm ▸ stable.frame, keep.trans stable.kept, stack.trans stable.stack⟩⟩

theorem copyPresenceAt {g : Grants} {s t : Cpu} (entry : Entry g s) (stable : Stable s t) (i j : Site)
    (encoding : instructionAt i = ⟨.mov .q (.reg .rdx) (.reg .rcx), 3⟩)
    (pc : t.rip = sitePC s.rip i) (next : offsets[i.val]! + 3 = offsets[j.val]!) :
    let u := writeRegPC t .rdx t.regs.rcx (sitePC s.rip j)
    Segment s t u [i] ∧ Stable s u ∧ u.rip = sitePC s.rip j := by
  have effect : step (instructionAt i) t = writeRegPC t .rdx t.regs.rcx (sitePC s.rip j) := by
    rw [encoding, step_mov_reg_reg .q .rdx .rcx (stable.running entry), pc, nextSite s.rip i j 3 next]
    simp [writeRegPC, Cpu.getReg, Regs.get, Value.writeView_q]
  have h := linearAt entry stable i pc effect rfl rfl rfl
  exact ⟨h.1, h.2, rfl⟩

theorem successAt {g : Grants} {s t : Cpu} (entry : Entry g s) (stable : Stable s t) (i j : Site)
    (encoding : instructionAt i = ⟨.mov .d (.reg .rax) (.imm 1), 5⟩)
    (pc : t.rip = sitePC s.rip i) (next : offsets[i.val]! + 5 = offsets[j.val]!) :
    let u := writeRegPC t .rax 1 (sitePC s.rip j)
    Segment s t u [i] ∧ Stable s u ∧ u.rip = sitePC s.rip j := by
  have effect : step (instructionAt i) t = writeRegPC t .rax 1 (sitePC s.rip j) := by
    rw [encoding, step_mov_reg_imm .d .rax 1 (stable.running entry), pc, nextSite s.rip i j 5 next]
    rfl
  have h := linearAt entry stable i pc effect rfl rfl rfl
  exact ⟨h.1, h.2, rfl⟩

def andState (s : Cpu) (mask pc : Val) : Cpu :=
  let v := s.regs.rdx &&& mask
  {s with
    regs := s.regs.set .rdx v
    flags := Flags.logic .q v (s.oracle.bits s.oracle.cursor) s.flags
    oracle := {s.oracle with cursor := s.oracle.cursor + 1}
    rip := pc}

theorem maskAt {g : Grants} {s t : Cpu} (entry : Entry g s) (stable : Stable s t) (i j : Site)
    (mask : Val) (encoding : instructionAt i = ⟨.bin .and .q (.reg .rdx) (.imm mask), 4⟩)
    (pc : t.rip = sitePC s.rip i) (next : offsets[i.val]! + 4 = offsets[j.val]!) :
    let u := andState t mask (sitePC s.rip j)
    Segment s t u [i] ∧ Stable s u ∧ u.rip = sitePC s.rip j := by
  have effect : step (instructionAt i) t = andState t mask (sitePC s.rip j) := by
    rw [encoding, step_and_reg_op .q .rdx false (.imm mask) (stable.running entry) rfl,
      pc, nextSite s.rip i j 4 next]
    simp [andState, Cpu.getReg, Cpu.readOperand, Regs.get, Value.writeView_q]
  have h := linearAt entry stable i pc effect rfl rfl rfl
  exact ⟨h.1, h.2, rfl⟩

def compareState (s : Cpu) (mask pc : Val) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rdx mask s.flags, rip := pc}

theorem compareAt {g : Grants} {s t : Cpu} (entry : Entry g s) (stable : Stable s t) (i j : Site)
    (mask : Val) (encoding : instructionAt i = ⟨.bin .cmp .q (.reg .rdx) (.imm mask), 4⟩)
    (pc : t.rip = sitePC s.rip i) (next : offsets[i.val]! + 4 = offsets[j.val]!) :
    let u := compareState t mask (sitePC s.rip j)
    Segment s t u [i] ∧ Stable s u ∧ u.rip = sitePC s.rip j ∧ u.flags.zf = (t.regs.rdx == mask) := by
  have effect : step (instructionAt i) t = compareState t mask (sitePC s.rip j) := by
    rw [encoding, step_cmp_reg_imm .q .rdx mask (stable.running entry), pc, nextSite s.rip i j 4 next]
    simp [compareState, Cpu.getReg, Regs.get]
  have h := linearAt entry stable i pc effect rfl rfl rfl
  exact ⟨h.1, h.2, rfl, Discv5.IPLAN.X86_64.sub_zf_q _ _ _⟩

def testState (s : Cpu) (pc : Val) : Cpu :=
  {s with
    flags := Flags.logic .q s.regs.rdx (s.oracle.bits s.oracle.cursor) s.flags
    oracle := {s.oracle with cursor := s.oracle.cursor + 1}
    rip := pc}

theorem testAt {g : Grants} {s t : Cpu} (entry : Entry g s) (stable : Stable s t) (i j : Site)
    (encoding : instructionAt i = ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩)
    (pc : t.rip = sitePC s.rip i) (next : offsets[i.val]! + 3 = offsets[j.val]!) :
    let u := testState t (sitePC s.rip j)
    Segment s t u [i] ∧ Stable s u ∧ u.rip = sitePC s.rip j ∧ u.flags.zf = (t.regs.rdx == 0#64) := by
  have effect : step (instructionAt i) t = testState t (sitePC s.rip j) := by
    rw [encoding, step_test_reg_reg .q .rdx .rdx (stable.running entry), pc, nextSite s.rip i j 3 next]
    simp [testState, Cpu.getReg, Regs.get]
  have h := linearAt entry stable i pc effect rfl rfl rfl
  have zero : (testState t (sitePC s.rip j)).flags.zf = (t.regs.rdx == 0#64) := by
    simp [testState, Flags.logic, Flags.fromResult, Value.isZero]
  exact ⟨h.1, h.2, rfl, zero⟩

end Discv5.ENREndpoint.X86_64
