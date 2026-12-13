import ImportedProofs.Secp256k1LiftX.RISCV64.CallStage
import Proofs.P256ModPow.RISCVInvocation
import Proofs.P256ModMul.RISCVGrants
import Proofs.ModularSub.RISCVAccess

namespace Discv5.Imported.Secp256k1LiftX.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.Linked (Replay)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.X25519.Invert.RISCV64 (DataGrants)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.P256.ModPow.RISCV64 (Readable Writable)
open Crypto.P256.ModMul (Modulus)
open Crypto.P256.ModMul.RISCV64
  (Footprints stackRegion resultRegion leftRegion rightRegion constantRegion)
open Crypto.P256.PointLoad.ARM64 (FieldOp)
open Crypto.P256.PointLoad.RISCV64 (Operands fieldRead fieldRun)

structure FieldResources (op : FieldOp) (s : CPU) : Prop where
  lhs : Readable s.mem (leftRegion s)
  rhs : Readable s.mem (rightRegion s)
  config : Readable s.mem (constantRegion s)
  result : Writable s.mem (resultRegion s)
  leftBound : (fieldRead s 11).value < (fieldRead s 13).value
  rightBound : (fieldRead s 12).value < (fieldRead s 13).value
  even : (s.reg 1).toNat % 2 = 0
  multiply : op = .mul →
    Readable s.mem (stackRegion s) ∧ Writable s.mem (stackRegion s) ∧ Footprints s ∧
      Modulus (fieldRead s 13).value (s.mem.read64 (s.reg 13 + 32#64)).toNat

theorem FieldResources.operands {op : FieldOp} {s : CPU} (c : FieldResources op s) : Operands op s :=
  ⟨c.leftBound, c.rightBound, c.even, fun h => (c.multiply h).2.2⟩

private theorem lift_grants (ops : List Crypto.Poly1305.RISCV64.Op) (s : CPU)
    (safe : Crypto.Poly1305.RISCV64.DataGrants ops s) :
    Crypto.AES128CTR.RISCV64.DataGrants (ops.map Crypto.AES128CTR.RISCV64.Op.core) s := by
  induction ops generalizing s with
  | nil => trivial
  | cons i rest ih => exact ⟨safe.1, ih (i.step s) safe.2⟩

theorem FieldResources.data {op : FieldOp} {s : CPU} (c : FieldResources op s) :
    DataGrants (nativeFieldCode op) s := by
  let grants : Crypto.P256.ModAdd.RISCV64.CallGrants s :=
    ⟨c.lhs.window, c.rhs.window,
      fun off even fits => c.config.window off even (by change _ ≤ 40; omega),
      c.result.window⟩
  have contract : Crypto.AES128CTR.RISCV64.DataGrants
      (Crypto.P256.PointLoad.RISCV64.fieldCode op) s := by
    cases op with
    | mul =>
      obtain ⟨rd, wr, _, _⟩ := c.multiply rfl
      exact lift_grants _ _
        (Crypto.P256.ModMul.RISCV64.call_grants s
          ⟨c.lhs.window, c.rhs.window, c.config.window, c.result.window, rd.window, wr.window⟩)
    | add => exact Crypto.P256.ModAdd.RISCV64.call_grants grants
    | sub => exact Crypto.P256.ModSub.RISCV64.call_grants grants
  have outer (code : List Crypto.AES128CTR.RISCV64.Op) (now : CPU)
      (safe : Crypto.AES128CTR.RISCV64.DataGrants code now) :
      DataGrants (code.map Crypto.X25519.Invert.RISCV64.Op.core) now := by
    induction code generalizing now with
    | nil => trivial
    | cons i rest ih => exact ⟨safe.1, ih (i.step now) safe.2⟩
  exact outer _ _ contract

theorem CallSite.field_from_resources (site : CallSite) (op : FieldOp) (kind : site.target = fieldRoutine op)
    {base : Addr} {s : CPU} (pc : s.pc = base + BitVec.ofNat 64 site.startOffset)
    (grants : Grants base s)
    (exec : CodeGrants ((images base).bytes (fieldRoutine op)) ((images base).address (fieldRoutine op)) s)
    (resources : FieldResources op (site.entered s)) :
    ∃ words : Words, Replay (images base) s (site.fieldEvents op s) (fieldRun op (site.entered s)) ∧
      FieldStage site op base s (fieldRun op (site.entered s)) words :=
  site.field_stage op kind pc grants exec resources.data resources.operands

end Discv5.Imported.Secp256k1LiftX.RISCV64
