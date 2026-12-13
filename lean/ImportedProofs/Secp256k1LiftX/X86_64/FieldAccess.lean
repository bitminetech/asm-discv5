import ImportedProofs.Secp256k1LiftX.X86_64.PowerGeometry
import Proofs.P256ModMul.X86Access
import Proofs.ModularAdd.X86Access

namespace Discv5.Imported.Secp256k1LiftX.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.HMACSHA256.X86_64 (savedBase)
open Crypto.P256.ModMul.X86_64 (CallGrants InputValues leftRegion rightRegion tableRegion
  resultRegion scratchRegion linkRegion)
open Crypto.P256.ModPow.X86_64 (Readable Writable checked_access)
open Crypto.P256.PointLoad.ARM64 (FieldOp)
open Crypto.P256.PointLoad.X86_64 (fieldCode fieldRun)

structure FieldWindows (a : Authority) (s : Cpu) : Prop where
  left : Readable (leftRegion s) a
  right : Readable (rightRegion s) a
  table : Readable (tableRegion s) a
  resultRead : Readable (resultRegion s) a
  resultWrite : Writable (resultRegion s) a
  scratchRead : Readable (scratchRegion s) a
  scratchWrite : Writable (scratchRegion s) a
  link : Readable (linkRegion s) a

private theorem lift_grants {a : Authority} {s : Cpu} {ops : List Instr}
    (checked : ops.all (fun i => Crypto.P256.ModAdd.X86_64.operationChecked i.op) = true)
    (data : Crypto.P256.ModAdd.X86_64.DataGrants a ops s) :
    Crypto.X86_64.LocalReplay.DataGrants a ops s := by
  induction ops generalizing s with
  | nil => exact trivial
  | cons i rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at checked
    have kind := Crypto.P256.ModAdd.X86_64.operation_checked checked.1
    obtain ⟨⟨events, seen, allowed⟩, tail⟩ := data
    exact ⟨⟨events, (Crypto.Kzg.FrMul.X86_64.base_accesses s i kind).trans seen, allowed⟩, ih checked.2 tail⟩

theorem FieldWindows.grants {a : Authority} {s : Cpu} (w : FieldWindows a s) (op : FieldOp)
    (inputs : op = .mul → InputValues s) (live : (fieldRun op s).ms = none) :
    Crypto.X86_64.LocalReplay.DataGrants a (fieldCode op) s := by
  have permits_read {r : Region} (h : Readable r a) := checked_access false h.extent h.read
  have permits_write {r : Region} (h : Writable r a) := checked_access true h.extent h.write
  have link : Crypto.Kzg.FrMul.X86_64.DataPermitted a ⟨false, s.regs.get .rsp, 8⟩ := by
    simpa only [linkRegion, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using
      permits_read w.link 0 8 (by change 8 ≤ 8; decide)
  let field : Crypto.P256.ModAdd.X86_64.Windows a s := ⟨
    fun off fits => permits_write w.resultWrite off 8 fits,
    fun off fits => permits_read w.resultRead off 8 fits,
    fun off fits => permits_read w.left off 8 fits,
    fun off fits => permits_read w.right off 8 fits,
    fun off fits => permits_read w.table off 8 (by change off + 8 ≤ 40; omega),
    fun off fits => permits_read w.link off 8 fits⟩
  cases op
  · have rights : CallGrants a s := ⟨
      permits_read w.left, permits_read w.right, permits_read w.table, permits_write w.resultWrite,
      fun off fits => permits_read w.scratchRead off 8 fits, fun off fits => permits_write w.scratchWrite off 8 fits, link⟩
    exact Crypto.P256.ModMul.X86_64.call_grants rfl (inputs rfl) rights
  · exact lift_grants (by decide +kernel)
      (Crypto.P256.ModAdd.X86_64.data_grants field Crypto.P256.ModAdd.X86_64.operands_checked live)
  · exact lift_grants (by decide +kernel)
      (Crypto.P256.ModAdd.X86_64.data_grants field (by decide +kernel) live)

end Discv5.Imported.Secp256k1LiftX.X86_64
