import Proofs.Discv5SetEndpointX86_64Native
import Proofs.Discv5IPLANX86_64Memory

namespace Discv5.SetEndpoint.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 4096


/-- Extensional equality accommodates different list representations of memory. -/
def PeerReadEq (m n : Mem) : Prop := ∀ p, m.read p = n.read p

theorem peer_readN {m n : Mem} (same : PeerReadEq m n) (p : Val) (width : Nat) :
    m.readN p width = n.readN p width := by
  exact Discv5.IPLAN.X86_64.readN_eq p width (fun a _ => same _)

theorem peer_write {m n : Mem} (same : PeerReadEq m n) (p : Val) (v : BitVec 8) :
    PeerReadEq (m.write p v) (n.write p v) := by
  intro q
  by_cases eq : q = p
  · subst q; simp
  · simpa only [Mem.read_write_ne _ _ _ _ eq] using same q

theorem peer_write_commute (m : Mem) (a p : Val) (b v : BitVec 8) (apart : a ≠ p) :
    PeerReadEq ((m.write a b).write p v) ((m.write p v).write a b) := by
  intro q
  by_cases left : q = a
  · subst q; simp [apart]
  · by_cases right : q = p
    · subst q; simp [apart.symm]
    · simp [left, right]

theorem peer_writeN_commute {m n : Mem} {a : Val} {b : BitVec 8}
    (same : PeerReadEq n (m.write a b)) (p v : Val) (width : Nat)
    (away : ∀ i < width, a ≠ p + BitVec.ofNat 64 i) :
    PeerReadEq (n.writeN p v width) ((m.writeN p v width).write a b) := by
  induction width generalizing m n p v with
  | zero => exact same
  | succ width ih =>
    have head : a ≠ p := by simpa using away 0 (by omega)
    have tail (i : Nat) (inside : i < width) : a ≠ p + 1#64 + BitVec.ofNat 64 i := by
      rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      exact away (1+i) (by omega)
    let w := v.setWidth 8
    have edge : PeerReadEq (n.write p w) ((m.write p w).write a b) :=
      fun q => (peer_write same p w q).trans (peer_write_commute m a p b w head q)
    exact ih edge _ _ tail

theorem peer_wrapper_fetch {base : Val} {s t : Cpu} {a : Val} {b : BitVec 8}
    (regs : t = {s with mem := t.mem}) (memory : PeerReadEq t.mem (s.mem.write a b))
    (away : ∀ i, i < Image.x86_64.length → base + BitVec.ofNat 64 i ≠ a) :
    fetch base t = fetch base s := by
  have pc := congrArg Cpu.rip regs
  have bytes : memoryImage base t.mem = memoryImage base s.mem := by
    unfold memoryImage
    apply List.map_congr_left
    intro i inside
    rw [memory, Mem.read_write_ne _ _ _ _ (away i (List.mem_range.mp inside))]
  unfold fetch
  rw [pc, bytes]

/-- A peer patch commutes with any checked read-only machine instruction
whose observed reads avoid that byte. -/
theorem peer_readOnly_step {s t : Cpu} {a : Val} {b : BitVec 8} {i : Instr}
    (regs : t = {s with mem := t.mem}) (memory : PeerReadEq t.mem (s.mem.write a b))
    (ordinary : Discv5.IPLAN.X86_64.ReadOnly i)
    (away : ∀ p n, (Discv5.IPLAN.X86_64.observe s i).read = some (p,n) →
      ∀ k < n, p + BitVec.ofNat 64 k ≠ a) :
    step i t = {step i s with mem := (step i t).mem} ∧
      PeerReadEq (step i t).mem ((step i s).mem.write a b) := by
  have reads : Discv5.IPLAN.X86_64.SameRead s t.mem i := by
    intro p n read k inside
    rw [memory, Mem.read_write_ne _ _ _ _ (away p n read k inside)]
  have replaced := ordinary.replaceMemory reads
  have effect := ordinary.memEffect (s := s)
  rw [regs, replaced]
  exact ⟨rfl, by simpa only [effect] using memory⟩

/-- Saved-register stack writes commute with a peer patch outside the pushed word. -/
theorem peer_push {s t : Cpu} {a : Val} {b : BitVec 8} (r : GPR) (len : Nat)
    (regs : t = {s with mem := t.mem}) (memory : PeerReadEq t.mem (s.mem.write a b))
    (live : s.ms = none)
    (away : ∀ k < 8, a ≠ s.regs.rsp - 8#64 + BitVec.ofNat 64 k) :
    step ⟨.push .q (.reg r),len⟩ t =
      {step ⟨.push .q (.reg r),len⟩ s with mem := (step ⟨.push .q (.reg r),len⟩ t).mem} ∧
    PeerReadEq (step ⟨.push .q (.reg r),len⟩ t).mem
      ((step ⟨.push .q (.reg r),len⟩ s).mem.write a b) := by
  have live' : t.ms = none := (congrArg Cpu.ms regs).trans live
  rw [step_push_reg .q r live', step_push_reg .q r live, regs]
  constructor
  · rfl
  · exact peer_writeN_commute memory _ _ _ away

theorem peer_pop {s t : Cpu} {a : Val} {b : BitVec 8} (r : GPR) (len : Nat)
    (regs : t = {s with mem := t.mem}) (memory : PeerReadEq t.mem (s.mem.write a b))
    (live : s.ms = none) (notSP : GPR.rsp ≠ r)
    (away : ∀ k < 8, s.regs.rsp + BitVec.ofNat 64 k ≠ a) :
    step ⟨.pop .q (.reg r),len⟩ t =
      {step ⟨.pop .q (.reg r),len⟩ s with mem := (step ⟨.pop .q (.reg r),len⟩ t).mem} ∧
    PeerReadEq (step ⟨.pop .q (.reg r),len⟩ t).mem
      ((step ⟨.pop .q (.reg r),len⟩ s).mem.write a b) := by
  have live' : t.ms = none := (congrArg Cpu.ms regs).trans live
  have read : t.mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
    apply Discv5.IPLAN.X86_64.readN_eq
    intro k fit
    have sep : s.regs.get .rsp + BitVec.ofNat 64 k ≠ a := by simpa [Regs.get] using away k fit
    rw [memory, Mem.read_write_ne _ _ _ _ sep]
  rw [step_pop_reg .q r live' notSP, step_pop_reg .q r live notSP, regs]
  simp only [read]
  exact ⟨trivial, memory⟩

theorem peer_call {s t : Cpu} {a : Val} {b : BitVec 8} (d : Val) (len : Nat)
    (regs : t = {s with mem := t.mem}) (memory : PeerReadEq t.mem (s.mem.write a b))
    (live : s.ms = none)
    (away : ∀ k < 8, a ≠ s.regs.rsp - 8#64 + BitVec.ofNat 64 k) :
    step ⟨.call (.rel d),len⟩ t =
      {step ⟨.call (.rel d),len⟩ s with mem := (step ⟨.call (.rel d),len⟩ t).mem} ∧
    PeerReadEq (step ⟨.call (.rel d),len⟩ t).mem
      ((step ⟨.call (.rel d),len⟩ s).mem.write a b) := by
  have live' : t.ms = none := (congrArg Cpu.ms regs).trans live
  by_cases canonicalTarget : canonical (s.rip + BitVec.ofNat 64 len + d) = true
  · have canon' : canonical (t.rip + BitVec.ofNat 64 len + d) = true := by rw [regs]; exact canonicalTarget
    rw [step_call_rel d live' canon', step_call_rel d live canonicalTarget, regs]
    exact ⟨rfl, peer_writeN_commute memory _ _ _ away⟩
  · rw [regs]
    simp [step,Cpu.stopped,live,Op.lockIllegal,canonicalTarget,Cpu.halt,PeerReadEq] at *
    exact memory

theorem peer_store {s t : Cpu} {a : Val} {b : BitVec 8} (sz : Size) (ea : Ea) (src : GPR) (len : Nat)
    (regs : t = {s with mem := t.mem}) (memory : PeerReadEq t.mem (s.mem.write a b))
    (live : s.ms = none) (unlocked : ea.lock = false)
    (away : ∀ k < sz.bytes, a ≠ ea.addr s (s.rip + BitVec.ofNat 64 len) + BitVec.ofNat 64 k) :
    step ⟨.mov sz (.mem ea) (.reg src),len⟩ t =
      {step ⟨.mov sz (.mem ea) (.reg src),len⟩ s with mem :=
        (step ⟨.mov sz (.mem ea) (.reg src),len⟩ t).mem} ∧
    PeerReadEq (step ⟨.mov sz (.mem ea) (.reg src),len⟩ t).mem
      ((step ⟨.mov sz (.mem ea) (.reg src),len⟩ s).mem.write a b) := by
  have live' : t.ms = none := (congrArg Cpu.ms regs).trans live
  rw [step_mov_mem_reg sz ea src live' unlocked, step_mov_mem_reg sz ea src live unlocked, regs]
  exact ⟨rfl, peer_writeN_commute memory _ _ _ away⟩

end Discv5.SetEndpoint.X86_64
