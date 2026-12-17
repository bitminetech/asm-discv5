import ImportedProofs.Discv5LookupStart.ARM64Entry

namespace Discv5.CandidateInsert.ARM64
open Arm64 Discv5.Baseline
open Discv5.PacketEncode.ARM64 (fixedRegs)
open Discv5.Bucket.ARM64 (write64_outside)

set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

variable {initial s t : State} {op : Instr} {a q : Address}

/-- Each retired instruction preserves the platform state and touches only
    bytes writable by this invocation, including in the four nested images. -/
def Safe (initial s : State) (op : Instr) :=
  let u := (program initial.pc).evalInst op s
  fixedRegs u = fixedRegs s ∧ ∀ q, ¬writableLoan initial q → u.mem.cells q = s.mem.cells q

theorem unchanged (fixed : fixedRegs ((program initial.pc).evalInst op s) = fixedRegs s)
    (same : ((program initial.pc).evalInst op s).mem = s.mem) : Safe initial s op :=
  ⟨fixed,fun _ _ => by rw [same]⟩

theorem pair_cells (v w : Address)
    (write : ∀ i < 16, writableLoan initial (a+BitVec.ofNat 64 i))
    (miss : ¬writableLoan initial q) :
    ((s.mem.write64 a v).write64 (a+8) w).cells q = s.mem.cells q := by
  rw [write64_outside,write64_outside]
  · rintro ⟨j,hj,rfl⟩
    exact miss (write j (by omega))
  · rintro ⟨j,hj,rfl⟩
    have b := write (8+j) (by omega)
    rw [BitVec.ofNat_add,← BitVec.add_assoc] at b
    exact miss b

theorem single_cells (v : Address)
    (write : ∀ i < 8, writableLoan initial (a+BitVec.ofNat 64 i))
    (miss : ¬writableLoan initial q) :
    (s.mem.write64 a v).cells q = s.mem.cells q := by
  apply write64_outside
  rintro ⟨j,hj,rfl⟩
  exact miss (write j hj)

theorem octet_cells (v : BitVec 8)
    (write : ∀ i < 1, writableLoan initial (a+BitVec.ofNat 64 i))
    (miss : ¬writableLoan initial q) :
    (s.mem.write8 a v).cells q = s.mem.cells q := by
  have sep : q ≠ a := by
    rintro rfl
    have eq := write 0 (by decide)
    simp only [BitVec.add_zero] at eq
    exact miss eq
  simp [Memory.write8,sep]

theorem access_pc (base : Address) (s : State) (i : Instr) : (observe base s i).pc = s.pc := by
  unfold observe
  split
  · split <;> rfl
  · split <;> rfl
  · unfold Discv5.CandidateFind.ARM64.observe
    split
    · rfl
    · unfold Discv5.Bucket.ARM64.observe
      split <;> rfl

end Discv5.CandidateInsert.ARM64
