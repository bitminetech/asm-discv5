import Proofs.Discv5ENREndpointX86_64Steps

namespace Discv5.ENREndpoint.X86_64

open X86

def relative (reg : GPR) (offset : Nat) : Ea :=
  {base := some reg, disp := BitVec.ofNat 64 offset}

def memoryUpdate (s t : Cpu) (off width : Nat) (val pc : Val) : Cpu :=
  {t with mem := t.mem.writeN (destination s + BitVec.ofNat 64 off) val width, rip := pc}

theorem storeAt {g : Grants} {s t : Cpu} (entry : Entry g s) (stable : Stable s t)
    (i j : Site) (off len : Nat) (sz : Size) (reg : GPR) (v : Val)
    (encoding : instructionAt i = ⟨.mov sz (.mem (relative .rsi off)) (.reg reg), len⟩)
    (pc : t.rip = sitePC s.rip i) (next : sitePC s.rip i + BitVec.ofNat 64 len = sitePC s.rip j)
    (value : t.getReg sz reg = v) (fit : off + sz.bytes ≤ 32) :
    let u := memoryUpdate s t off sz.bytes v (sitePC s.rip j)
    Segment s t u [i] ∧ Stable s u ∧ u.rip = sitePC s.rip j := by
  have target : (relative .rsi off).addr t (t.rip + BitVec.ofNat 64 len) =
      destination s + BitVec.ofNat 64 off := by
    rw [← stable.destination]
    simp [relative, Ea.addr, Ea.offset, Regs.get, destination]
  have effect : step (instructionAt i) t = memoryUpdate s t off sz.bytes v (sitePC s.rip j) := by
    rw [encoding, step_mov_mem_reg sz _ _ (stable.running entry) rfl]
    rw [target, value, pc, next]
    rfl
  exact ⟨oneSite entry stable i pc (observation_fixed stable i pc) effect,
    ⟨stable.frame.store entry fit v, stable.kept, stable.stack⟩, rfl⟩

theorem storeImmAt {g : Grants} {s t : Cpu} (entry : Entry g s) (stable : Stable s t)
    (i j : Site) (off len : Nat) (v : Val)
    (encoding : instructionAt i = ⟨.mov .q (.mem (relative .rsi off)) (.imm v), len⟩)
    (pc : t.rip = sitePC s.rip i) (next : sitePC s.rip i + BitVec.ofNat 64 len = sitePC s.rip j)
    (fit : off + 8 ≤ 32) :
    let u := memoryUpdate s t off 8 v (sitePC s.rip j)
    Segment s t u [i] ∧ Stable s u ∧ u.rip = sitePC s.rip j := by
  have target : (relative .rsi off).addr t (t.rip + BitVec.ofNat 64 len) =
      destination s + BitVec.ofNat 64 off := by
    rw [← stable.destination]
    simp [relative, Ea.addr, Ea.offset, Regs.get, destination]
  have effect : step (instructionAt i) t = memoryUpdate s t off 8 v (sitePC s.rip j) := by
    rw [encoding, step_storeImm t len _ _ (stable.running entry) rfl, target, pc, next]
    rfl
  exact ⟨oneSite entry stable i pc (observation_fixed stable i pc) effect,
    ⟨stable.frame.store entry fit v, stable.kept, stable.stack⟩, rfl⟩

def writeRegPC (s : Cpu) (r : GPR) (v pc : Val) : Cpu :=
  {s with regs := s.regs.set r v, rip := pc}

theorem volatile_kept (s : Cpu) (r : GPR) (volatile : r = .rax ∨ r = .rcx ∨ r = .rdx) (v pc : Val) :
    kept (writeRegPC s r v pc) = kept s ∧ (writeRegPC s r v pc).regs.rsp = s.regs.rsp := by
  rcases volatile with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

theorem loadAt {g : Grants} {s t : Cpu} (entry : Entry g s) (stable : Stable s t)
    (i j : Site) (off len : Nat) (sz : Size) (reg : GPR) (v : Val)
    (encoding : instructionAt i = ⟨.mov sz (.reg reg) (.mem (relative .rdi off)), len⟩)
    (pc : t.rip = sitePC s.rip i) (next : sitePC s.rip i + BitVec.ofNat 64 len = sitePC s.rip j)
    (volatile : reg = .rax ∨ reg = .rcx ∨ reg = .rdx)
    (near : 80 ≤ off) (fit : off + sz.bytes ≤ 128)
    (value : Value.writeView sz (t.regs.get reg)
      (s.mem.readN (source s + BitVec.ofNat 64 off) sz.bytes) = v) :
    let u := writeRegPC t reg v (sitePC s.rip j)
    Segment s t u [i] ∧ Stable s u ∧ u.rip = sitePC s.rip j := by
  have target : (relative .rdi off).addr t (t.rip + BitVec.ofNat 64 len) =
      source s + BitVec.ofNat 64 off := by
    rw [← stable.source]
    simp [relative, Ea.addr, Ea.offset, Regs.get, source]
  have effect : step (instructionAt i) t = writeRegPC t reg v (sitePC s.rip j) := by
    rw [encoding, step_mov_reg_mem sz reg _ (stable.running entry) rfl, target,
      show t.mem.readSize sz _ = t.mem.readN (source s + BitVec.ofNat 64 off) sz.bytes from rfl,
      stable.frame.load entry near fit, value, pc, next]
    rfl
  have keep := volatile_kept t reg volatile v (sitePC s.rip j)
  exact ⟨oneSite entry stable i pc (observation_fixed stable i pc) effect,
    ⟨stable.frame, keep.1.trans stable.kept, keep.2.trans stable.stack⟩, rfl⟩

end Discv5.ENREndpoint.X86_64
