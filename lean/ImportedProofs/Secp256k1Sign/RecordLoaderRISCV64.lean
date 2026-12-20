import ImportedProofs.Secp256k1Sign.RecordBlockRISCV64
import ImportedProofs.Secp256k1Sign.CopyLoaderRISCV64
import ImportedProofs.Discv5ReseedRISCV64.LocalSafety

namespace Discv5.RecordBuild.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.Reseed.RISCV64 (WrapperFetchPermission SamePermission step_preserves_permission)
open Crypto.ARM64.Imported (allPerm_true_iff)

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

structure CallerCode (linked : LinkLayout) (s : CPU) : Prop where
  executable : ∀ j < (image linked).length,
    (s.mem.perm (linkedAddress linked + BitVec.ofNat 64 j)).x = true
  instructions : ∀ site ∈ sites linked,
    let a := linkedAddress linked + BitVec.ofNat 64 site.offset
    a.toNat % 2 = 0 ∧ WrapperFetchPermission {s with pc := a} ∧
      instructionBits s.mem a = site.encoding.fetchResult

theorem site_fetch_bytes (linked : LinkLayout) :
    ∀ site ∈ sites linked, site.offset + 4 ≤ (image linked).length ∧ site.encoding.width ≤ 4 := by
  cases linked <;> decide +kernel

theorem CallerCode.retained {linked : LinkLayout} {s t : CPU}
    (loaded : CallerCode linked s) (perm : SamePermission s t)
    (kept : ∀ p, (s.mem.perm p).x = true → t.mem.read8 p = s.mem.read8 p) :
    CallerCode linked t := by
  constructor
  · intro j fit
    rw [← perm]
    exact loaded.executable j fit
  intro site member
  obtain ⟨aligned, fetch, bits⟩ := loaded.instructions site member
  have bounds := site_fetch_bytes linked site member
  have same : ∀ j < 4, t.mem.read8 (linkedAddress linked + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 j) =
      s.mem.read8 (linkedAddress linked + BitVec.ofNat 64 site.offset + BitVec.ofNat 64 j) := by
    intro j inside
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact kept _ (loaded.executable _ (by omega))
  obtain ⟨rights, eq⟩ := Discv5.IDSign.RISCV64.retained_fetch perm same fetch
  exact ⟨aligned, rights, eq.trans bits⟩

theorem CallerCode.after {linked : LinkLayout} {s : CPU} (loaded : CallerCode linked s)
    {site : Site} {op : Crypto.AES128CTR.RISCV64.Op}
    (step : VirtualLocalAt linked (linkedAddress linked) s site op) :
    CallerCode linked (op.step s) := by
  apply loaded.retained (fun p => (op.permissions s p).symm)
  intro p x
  exact Crypto.ARM64.Imported.read8_of_cell p
    (op.protected_cell s p (List.all_eq_true.mpr step.data) (by simp [x]))

theorem CallerCode.scalar {linked : LinkLayout} {s : CPU} (loaded : CallerCode linked s)
    {site : Site} {i : Instruction} (member : site ∈ sites linked)
    (pc : s.pc = linkedAddress linked + BitVec.ofNat 64 site.offset)
    (projected : aesInstruction (site.encoding.width, site.instr) = some (ordinary i))
    (data : ∀ access ∈ i.op.accesses s, access.permitted s.mem = true) :
    VirtualLocalAt linked (linkedAddress linked) s site (ordinary i) := by
  obtain ⟨aligned, exec, encoded⟩ := loaded.instructions site member
  have supported := List.all_eq_true.mp (local_supported linked) site member
  simp only [checkedOp, projected, Bool.and_eq_true, beq_iff_eq] at supported
  have bounds := site_fetch_bytes linked site member
  have same : ({s with pc := linkedAddress linked + BitVec.ofNat 64 site.offset} : CPU) = s := by rw [← pc]
  refine ⟨member, pc, projected, pc ▸ aligned, same ▸ exec, ?_, supported.2, supported.1, ?_⟩
  · rw [pc]
    exact encoded
  intro access occurs
  change access ∈ Access.fetch s.pc i.bytes :: i.op.accesses s at occurs
  rcases List.mem_cons.mp occurs with rfl | h
  · have width : i.bytes = site.encoding.width := supported.2
    simp only [Access.permitted, Bool.and_eq_true, beq_iff_eq]
    refine ⟨pc ▸ aligned, (allPerm_true_iff s.mem (·.x) s.pc i.bytes).mpr ?_⟩
    intro j fit
    rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact loaded.executable _ (by omega)
  · exact data _ h

end Discv5.RecordBuild.RISCV64
