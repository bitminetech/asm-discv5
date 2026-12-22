import ImportedProofs.Secp256k1Sign.DatagramResumeRISCV64
import ImportedProofs.Secp256k1Sign.DatagramNativeRISCV64

namespace Discv5.OnDatagram.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Copy.RISCV64 (Placement Call Entry virtualMemory)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState projected_reg projected_read
  copy_preserved_cell)
open Discv5.RecordChange.RISCV64 (projection copy_projection)
open Discv5.RecordBuild.Change (window)

set_option maxHeartbeats 5800000
set_option maxRecDepth 52000

variable {l : LinkLayout} {b : Buffers} {i : Input}
  {layout : TranslatedMemory} {p : Placement} {m n : RegisterMachine} {s t : CPU}
  {xs : List Copy.RISCV64.Access}

/-- The copy placement and the caller need agree only at the source
    and destination bytes used by the copy. -/
structure MoveMapping (layout : TranslatedMemory) (p : Placement) (c : CopySite) : Prop where
  src : ∀ j < c.bytes, let q := c.src + BitVec.ofNat 64 j
    layout.observed q ∧ layout.backing q = p.physical q
  dst : ∀ j < c.bytes, let q := c.dst + BitVec.ofNat 64 j
    layout.observed q ∧ layout.backing q = p.physical q

variable {c : CopySite}

theorem MoveEntry.project (a : MoveEntry c p m) (call : Call c.pc m n xs)
    (v : VirtualState layout m s) (w : MoveMapping layout p c) :
    let t := projection layout n s
    c.Written layout.backing s.mem.read8 t.mem.read8 ∧
    t.pc = c.back ∧ t.reg 2 = c.stack ∧ t.reg 9 = s.reg 9 ∧
    t.reg 18 = s.reg 18 ∧ t.reg 26 = s.reg 26 := by
  obtain ⟨data,pc,sp,kept,_⟩ := a.result call
  have mapped := (copy_projection a.ready call v).mapped
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_,?_⟩
  · intro j hj
    have dst := w.dst j hj
    have src := w.src j hj
    have left := mapped.ram _ dst.1
    have right := v.ram _ src.1
    rw [dst.2] at left
    rw [src.2] at right
    exact left.symm.trans ((data.bytes j hj).trans right)
  · intro q hq
    apply copy_preserved_cell a.ready call v q
    rintro ⟨j,hj,hit⟩
    have size : (Copy.RISCV64.output m).size = c.bytes := by
      rw [Copy.RISCV64.output,a.length]
    rw [size] at hj
    apply hq j hj
    rw [(w.dst j hj).2]
    rw [a.dst] at hit
    exact BitVec.eq_of_toNat_eq hit
  · change (n.regs.get? .PC).getD 0 = _
    rw [pc]
    rfl
  · unfold projection
    rw [projected_reg]
    change ((n.regs.get? .x2).map id).getD 0 = _
    rw [sp]
    rfl
  · unfold projection
    rw [projected_reg,show readGpr n 9 = readGpr m 9 from
      congrArg (Option.map id) (kept.protectedRegisters .x9 rfl),v.regs.gprs]
    rfl
  · unfold projection
    rw [projected_reg,show readGpr n 18 = readGpr m 18 from
      congrArg (Option.map id) (kept.protectedRegisters .x18 rfl),v.regs.gprs]
    rfl
  · unfold projection
    rw [projected_reg,show readGpr n 26 = readGpr m 26 from
      congrArg (Option.map id) (kept.protectedRegisters .x26 rfl),v.regs.gprs]
    rfl

end Discv5.OnDatagram.RISCV64
