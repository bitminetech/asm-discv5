import ImportedProofs.Discv5ReseedRISCV64.WholeSchedule

namespace Discv5.Reseed.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort

set_option maxRecDepth 21000
set_option maxHeartbeats 6800000

/-- Code, buffer addresses, continuation and stack placement are public.
The incoming key and entropy bytes may differ independently. -/
structure SameReseedPublic (s t : CPU) : Prop where
  state : s.reg 10 = t.reg 10
  entropy : s.reg 11 = t.reg 11
  stack : s.reg 2 = t.reg 2
  continuation : s.reg 1 = t.reg 1

theorem SameReseedPublic.frame {s t : CPU} (h : SameReseedPublic s t) : frame s = frame t := by
  unfold Discv5.Reseed.RISCV64.frame
  rw [h.stack]

theorem SameReseedPublic.key {s t : CPU} (h : SameReseedPublic s t) : key s = key t := by
  unfold Discv5.Reseed.RISCV64.key
  rw [h.state]

theorem SameReseedPublic.copy {s t : CPU} (h : SameReseedPublic s t) :
    copyOutput s = copyOutput t := by
  unfold copyOutput
  rw [h.frame]

theorem prefixData_public {s t : CPU} (h : SameReseedPublic s t) : prefixData s = prefixData t := by
  simp only [prefixData,h.frame,h.state]

theorem SHA_public_of_reseed {which : LinkedImage} {base : Addr} {s t a b : CPU}
    (left : CallerEntry (shaBase which base) a (reseedMessage s) 88)
    (right : CallerEntry (shaBase which base) b (reseedMessage t) 88)
    (h : SameReseedPublic s t)
    (leftArgs : a.reg 1 = base + 90#64 ∧ a.reg 2 = frame s ∧
      a.reg 10 = frame s + 112#64 ∧ a.reg 11 = key s)
    (rightArgs : b.reg 1 = base + 90#64 ∧ b.reg 2 = frame t ∧
      b.reg 10 = frame t + 112#64 ∧ b.reg 11 = key t) :
    SamePublicCall a b (reseedMessage s) (reseedMessage t) := by
  obtain ⟨linkA,stackA,inputA,outputA⟩ := leftArgs
  obtain ⟨linkB,stackB,inputB,outputB⟩ := rightArgs
  have input : a.reg 10 = b.reg 10 := by rw [inputA,inputB,h.frame]
  have regs : PublicAgreement (publicRegs entryPublicRegs) a b := by
    refine ⟨left.pc.trans right.pc.symm,?_⟩
    intro r found
    have casesOf : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 10 ∨ r = 11 := by
      simpa [publicRegs,entryPublicRegs] using found
    rcases casesOf with rfl | rfl | rfl | rfl | rfl
    · simp [CPU.reg]
    · rw [linkA,linkB]
    · rw [stackA,stackB,h.frame]
    · exact input
    · rw [outputA,outputB,h.key]
  refine ⟨regs,(reseed_length s).trans (reseed_length t).symm,?_⟩
  unfold inputPayload
  rw [left.offsetValue,right.offsetValue,input]
  rfl

theorem ReseedTraceShape.public {which : LinkedImage} {base : Addr} {s t : CPU}
    {a b : ReseedObservation} (left : ReseedTraceShape which base s a)
    (right : ReseedTraceShape which base t b) (h : SameReseedPublic s t) : a = b := by
  have before : a.beforeCopy = b.beforeCopy := by rw [left.prefixShape,right.prefixShape,prefixData_public h]
  have copyBranch := left.copyBranch.trans right.copyBranch.symm
  have copy : a.copy = b.copy := by
    rw [left.copyShape,right.copyShape]
    simp only [publicCopyTrace,h.copy,h.entropy]
  have resume := left.resumeShape.trans right.resumeShape.symm
  have shaBranch := left.shaBranch.trans right.shaBranch.symm
  have sha : a.sha = b.sha := by
    obtain ⟨u,entryU,retU,spU,inU,outU,trU⟩ := left.shaShape
    obtain ⟨v,entryV,retV,spV,inV,outV,trV⟩ := right.shaShape
    rw [trU,trV]
    exact public_sha entryU entryV (SHA_public_of_reseed entryU entryV h
      ⟨retU,spU,inU,outU⟩ ⟨retV,spV,inV,outV⟩)
  have restore : a.restore = b.restore := by rw [left.restoreShape,right.restoreShape,h.frame]
  cases a
  cases b
  simp_all

theorem ReseedTraceShape.timing {which : LinkedImage} {base : Addr} {s t : CPU}
    {a b : ReseedObservation} (left : ReseedTraceShape which base s a)
    (right : ReseedTraceShape which base t b) (h : SameReseedPublic s t)
    (charge : Access → Nat) : traceCost charge a.events = traceCost charge b.events := by
  rw [left.public right h]

end Discv5.Reseed.RISCV64
