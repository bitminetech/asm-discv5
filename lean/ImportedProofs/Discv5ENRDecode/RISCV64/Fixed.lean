import ImportedProofs.Discv5ENRDecode.RISCV64.Invalid
import Proofs.Discv5IDVerifyRISCV64SHARegisters

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


open Discv5.IDVerify.RISCV64 (preservesRegister instruction_preserves)

def PlatformRegs (s t : CPU) := ∀ r : Reg, r = 3 ∨ r = 4 → t.reg r = s.reg r

theorem PlatformRegs.trans {s t u : CPU} (a : PlatformRegs s t) (b : PlatformRegs t u) : PlatformRegs s u :=
  fun r h => (b r h).trans (a r h)

def hmacKeeps (r : Reg) : Crypto.HMACSHA256.RISCV64.Op → Bool
  | .scalar i => preservesRegister r i.op
  | .sub d .. | .lui d .. | .jal d .. => d != r

def LocalOp.keeps (r : Reg) : LocalOp → Bool
  | .common (.core (.core (.core op))) => hmacKeeps r op
  | .common (.core (.mul _ d ..)) | .common (.loadUnsignedWord d ..)
  | .half d .. | .ori d .. => d != r
  | _ => false

theorem hmac_keeps {r : Reg} {op : Crypto.HMACSHA256.RISCV64.Op}
    (s : CPU) (nz : r ≠ 0#5) (h : hmacKeeps r op = true) : (op.step s).reg r = s.reg r := by
  cases op with
  | scalar i => exact instruction_preserves (i := i) h
  | jal d off =>
    simp only [hmacKeeps, bne_iff_ne] at h
    change (s.put d (s.pc + 4#64)).reg r = s.reg r
    simp [reg_put, nz, Ne.symm h]
  | _ =>
    simp only [hmacKeeps, bne_iff_ne] at h
    simp [Crypto.HMACSHA256.RISCV64.Op.step, reg_put, nz, Ne.symm h]

theorem LocalOp.register {r : Reg} (op : LocalOp) (s : CPU)
    (nz : r ≠ 0#5) (h : op.keeps r = true) : (op.step s).reg r = s.reg r := by
  cases op with
  | half | ori =>
    simp only [LocalOp.keeps, bne_iff_ne] at h
    simp [LocalOp.step, reg_put, nz, Ne.symm h]
  | common op =>
    cases op with
    | loadUnsignedWord =>
      simp only [LocalOp.keeps, bne_iff_ne] at h
      simp [LocalOp.step, Crypto.AES128CTR.RISCV64.Op.step, reg_put, nz, Ne.symm h]
    | core op =>
      cases op with
      | mul =>
        simp only [LocalOp.keeps, bne_iff_ne] at h
        simp [LocalOp.step, Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step, reg_put, nz, Ne.symm h]
      | core op =>
        cases op with
        | core v => exact hmac_keeps (op := v) s nz h
        | _ => contradiction
      | _ => contradiction
    | _ => contradiction

private def fixedSite (site : Site) :=
  (localOp site.encoding.width site.instr).any (fun op => op.keeps 3 && op.keeps 4)

private theorem sites_keep (linked : LinkedImage) : (sites linked).all fixedSite = true := by
  cases linked <;> decide +kernel

theorem LogicalLocalPath.fixed {linked : LinkedImage} {base : Addr} {s t : CPU} {rows : List Site}
    (p : LogicalLocalPath linked base s rows t) : PlatformRegs s t := by
  induction p with
  | nil => exact fun _ _ => rfl
  | cons first _ ih =>
    have h := List.all_eq_true.mp (sites_keep linked) _ first.member
    simp only [fixedSite, first.projection, Option.any_some, Bool.and_eq_true] at h
    refine PlatformRegs.trans ?_ ih
    intro r hr
    rcases hr with rfl | rfl
    · exact LocalOp.register _ _ (by decide) h.1
    · exact LocalOp.register _ _ (by decide) h.2

end Discv5.ENRDecode.RISCV64
