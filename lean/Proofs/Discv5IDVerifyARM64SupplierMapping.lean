import Proofs.Discv5IDVerifyARM64SupplierBorrow

namespace Discv5.IDVerify.Supplier.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution Operation)
open Crypto.ChaCha20.ARM64 (execute)

set_option maxRecDepth 30000
set_option maxHeartbeats 3600000

/-- Stores can cancel lazy reclamation, but cannot change the mapping,
    anonymous flag, or any protection bit of an already mapped byte. -/
def mapping (m : Memory) (p : BitVec 64) :=
  (m.rawPerm p).map (fun perm => {perm with lazyFree := false})

private theorem byte_mapping (m : Memory) (q p : BitVec 64) (v : BitVec 8) :
    mapping (m.write8 q v) p = mapping m p := by
  by_cases h : p = q
  · subst q
    unfold mapping
    simp only [Memory.rawPerm,Memory.write8,if_true]
    cases m.cells p with
    | none => rfl
    | some pair => obtain ⟨o,_⟩ := pair; cases o <;> rfl
  · simp [mapping,Memory.rawPerm,Memory.write8,h]

private theorem sized_mapping (m : Memory) (size : MemWidth) (q p v : BitVec 64) :
    mapping (m.writeSized size q v) p = mapping m p := by
  cases size <;> simp only [Memory.writeSized,Memory.write16,Memory.write32,Memory.write64,byte_mapping]

private theorem ordinary_mapping (i : Instr) (h : permittedInstruction i = true)
    (s : State) (p : BitVec 64) : mapping (execute i s).mem p = mapping s.mem p := by
  unfold execute
  cases i <;> simp only [permittedInstruction,Bool.false_eq_true] at h
  case str size rt addr =>
    change mapping (execStr size rt addr s).mem p = _
    simp only [execStr]
    repeat' split
    all_goals simp only [State.advancePC,State.setMem,State.setStatus,State.writeReg64,sized_mapping]
  case stp width a b addr =>
    change mapping (execStp width a b addr s).mem p = _
    simp only [execStp]
    repeat' split
    all_goals simp only [State.advancePC,State.setMem,State.setStatus,State.writeReg64,sized_mapping]
  all_goals simp only [execInstWithSvc,execLdr,execLdp,execAddSubImm,execLogicalImm,execMoveWide,
    execBitfield,execLogicalShift,execAddSubShift,execAddSubExt,execDataProc1]
  all_goals repeat' split
  all_goals rfl

theorem instruction_mapping {i : Instr} (ok : Operation i) (s : State) (p : BitVec 64) :
    mapping (execute i s).mem p = mapping s.mem p := by
  cases ok with
  | call => rfl
  | pure e => rw [e.keepsMemory]
  | localStep h =>
    rcases Crypto.Poly1305.ARM64.local_cases h with normal|extra
    · exact ordinary_mapping i normal s p
    · unfold execute
      cases i <;> simp only [Crypto.Poly1305.ARM64.extraScalar,Bool.false_eq_true] at extra
      all_goals simp only [execInstWithSvc,execAddSubCarry,execDataProc3,execCondSelect]
      all_goals repeat' split
      all_goals rfl

theorem serial_mapping {ι : Type} {image : ι → Program} {s t : State} {events}
    (run : LinkedExecution image s events t) (p : BitVec 64) : mapping t.mem p = mapping s.mem p := by
  induction run with
  | nil => rfl
  | step ok _ _ _ _ ih => exact ih.trans (instruction_mapping ok _ p)

private theorem recover {m : Memory} {p : BitVec 64} (present : (m.perm p).r = true)
    (ready : m.isLazyFree p = false) :
    m.cells p = some (mapping m p,m.read8 p) := by
  unfold mapping
  simp only [Memory.perm,Memory.isLazyFree,Memory.rawPerm,Memory.read8] at *
  cases cell : m.cells p with
  | none => rw [cell] at present; contradiction
  | some pair =>
    obtain ⟨o,v⟩ := pair
    cases o with
    | none => rfl
    | some perm =>
      rw [cell] at ready
      change perm.lazyFree = false at ready
      cases perm
      simp_all

theorem cell_of_mapping {m n : Memory} {p : BitVec 64}
    (same : mapping n p = mapping m p)
    (before : (m.perm p).r = true) (after : (n.perm p).r = true)
    (a : m.isLazyFree p = false) (b : n.isLazyFree p = false)
    (v : n.read8 p = m.read8 p) : n.cells p = m.cells p := by
  rw [recover after b,recover before a,same,v]

end Discv5.IDVerify.Supplier.ARM64
