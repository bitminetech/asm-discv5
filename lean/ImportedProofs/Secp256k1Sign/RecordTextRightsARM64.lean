import ImportedProofs.Secp256k1Sign.RecordTailEntryARM64
import ImportedProofs.Secp256k1Sign.RecordSignScheduleARM64

namespace Discv5.RecordBuild.ARM64
open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address Region)
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256 (regionSlice_inside stackRegion)
open Crypto.Secp256k1.Sign.ARM64 (borrowScope resultBuffer)
open Discv5.IDSign.ARM64 (Nested Loan Preserved Scheduled)
set_option maxRecDepth 42000
set_option maxHeartbeats 3300000

variable {state work base pc back : Address} {s t i : State} {m n : Memory} {word : Nat → BitVec 32}
    {scope : BorrowScope} {c : Nested false .linux base} {l : LinkLayout}

def TextRights (m n : Memory) : Prop :=
  ∀ q, (m.perm q).x = true → n.cells q = m.cells q

theorem TextRights.fetch (h : TextRights m n) (q : Address)
    (ok : m.canExec q 4 = true) : n.canExec q 4 = true := by
  apply (canExec_cells_eq n m q 4 _).trans ok
  exact fun j hj => h _ ((allPerm_true_iff m (·.x) q 4).mp ok j hj)

theorem ResidentCall.text {count : Nat} (a : ResidentCall work pc back count word m)
    (h : TextRights m n) : ResidentCall work pc back count word n := by
  apply a.transport _ h.fetch
  intro q hit
  obtain ⟨k,fit,rfl⟩ := contains_offset (p := pc) (size := 4*count) hit
  apply h
  let off := pc + BitVec.ofNat 64 (4*(k/4))
  have ok : m.canExec off 4 = true := (a.image ⟨k/4,by omega⟩).2.1
  have eq : pc + BitVec.ofNat 64 k = off + BitVec.ofNat 64 (k%4) := by
    unfold off
    rw [BitVec.add_assoc,← BitVec.ofNat_add,show 4*(k/4)+k%4 = k by omega]
  rw [eq]
  exact (allPerm_true_iff m (·.x) off 4).mp ok _ (by omega)

theorem sign_text_rights (pos : SignPosition state work c.cpu)
    (room : SignSpace state work 2032) (loan : Loan c scope)
    (grant : SignGrant state work base i) (before : RecordBuild.Stable work 2032 96 i.mem c.cpu.mem)
    (kept : Preserved c scope t) : TextRights c.cpu.mem t.mem := by
  intro q hit
  apply kept q (loan.grants.execute q hit)
  have no (ok : i.mem.canWrite q 1 = true) : False := by
    have same := (before.writes q 1).trans ok
    simp [Memory.canWrite,Memory.allPerm,hit] at same
  rintro (frame | out)
  · rw [pos.private_window] at frame
    apply no
    exact grant.lowerWrite.write _ (regionSlice_inside _ 0 2032 room.valid
      (by change 0 + 2032 ≤ 2032;decide) q frame)
  · rw [pos.output_eq] at out
    exact no (grant.bufferWrite.write _ (room.result_inside q out))

end Discv5.RecordBuild.ARM64
