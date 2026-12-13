import ImportedProofs.Secp256k1PointAffine.RISCV64.ProductAdmission

namespace Discv5.Imported.Secp256k1PointAffine.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.X25519.Invert.RISCV64 (observations)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.P256.ModMul.RISCV64 (program resultRegion leftRegion rightRegion constantRegion stackRegion stableRegisters saveRegs)

structure ProductReturned (site : ProductSite) (s t out : CPU) : Prop where
  pc : out.pc = site.continueAt s.pc
  pointers : Pointers s out
  globals : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → out.reg r = t.reg r
  value : (readLimbs out.mem (productOutput s site).base).value =
    Crypto.P256.ModMul.referenceValue prime (readLimbs t.mem (productLeft s site).base).value
      (readLimbs t.mem (productRight s site).base).value
  frame : ∀ p, ¬(productStack s).Contains p → ¬(productOutput s site).Contains p →
    out.mem.cells p = t.mem.cells p

def ProductSite.trace (site : ProductSite) (t : CPU) : List (List Access) :=
  observations site.ops t ++ Crypto.Poly1305.RISCV64.observations program (site.callee t)

attribute [local irreducible] ProductSite.callee productInvocation

set_option maxRecDepth 16000 in
theorem product_effect {s t : CPU} (c : WrapperEntry s) (site : ProductSite)
    (ptr : Pointers s t) (memory : NativeMemory s t) (pc : t.pc = s.pc + BitVec.ofNat 64 site.startOffset)
    (spec : ProductOperands site s t) :
    ∃ out, Replay (familyAt s.pc) t (site.trace t) out ∧ ProductReturned site s t out := by
  let inv := productInvocation c site ptr memory pc spec
  let live := site.callee t
  let thin := productView site s.pc t
  have cpu : inv.cpu = thin := productInvocation_cpu c site ptr memory pc spec
  have e := site.call_effect t pc
  have front := site.replay pc memory.image memory.wrapperExec
  have liveImage := front.keeps_code memory.image
  have same : OctetAgreement thin live := productView_octets site s.pc t
  have rights : RightsLift thin.mem live.mem := view_rights _ _
  obtain ⟨out, back, result, last, frame⟩ := product_core inv cpu same rights (view_loaded liveImage)
  have outReg (r : Reg) : out.reg r = (Crypto.Poly1305.RISCV64.execute program thin).reg r :=
    congrArg (fun regs => (CPU.mk 0 regs out.mem).reg r) last.registers.symm
  have inReg (r : Reg) : inv.cpu.reg r = live.reg r :=
    congrArg (fun s => s.reg r) cpu |>.trans
      (congrArg (fun regs => (CPU.mk 0 regs out.mem).reg r) same.registers)
  have linked : Replay (familyAt s.pc) t (site.trace t) out := by
    unfold ProductSite.trace
    have eq : Crypto.Poly1305.RISCV64.observations program thin =
        Crypto.Poly1305.RISCV64.observations program live := by
      -- The entry projection keeps the operand bytes even where it reduces permissions.
      have eq' (ops : List Crypto.Poly1305.RISCV64.Op) {left right : CPU}
          (h : OctetAgreement left right) :
          Crypto.Poly1305.RISCV64.observations ops left = Crypto.Poly1305.RISCV64.observations ops right := by
        induction ops generalizing left right with
        | nil => rfl
        | cons op rest ih =>
          let lifted := Crypto.P256.ModPow.RISCV64.liftProduct op
          change lifted.accesses left :: Crypto.Poly1305.RISCV64.observations rest (lifted.step left) =
            lifted.accesses right :: Crypto.Poly1305.RISCV64.observations rest (lifted.step right)
          rw [h.accesses lifted, ih (h.step lifted)]
      exact eq' _ same
    rw [← eq]
    exact front.append back
  have rg (r : Reg) (kept : r ∈ stableRegisters ++ saveRegs) (ra : r ≠ 1#5) (a0 : r ≠ 10#5)
      (a1 : r ≠ 11#5) (a2 : r ≠ 12#5) (a3 : r ≠ 13#5) : out.reg r = t.reg r :=
    (outReg r).trans ((result.saved r kept).trans ((inReg r).trans (e.retained r ra a0 a1 a2 a3)))
  refine ⟨out, linked, ⟨last.pc.symm.trans (result.pc.trans ((inReg 1).trans e.link)), ?_, ?_, ?_, ?_⟩⟩
  · refine ⟨(outReg 2).trans (result.stack.trans ((inReg 2).trans
      ((e.retained 2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ptr.sp))),
      (rg 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ptr.xy,
      (rg 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ptr.point,
      (rg 27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ptr.table⟩
  · intro r h
    rcases h with rfl | rfl
    · exact rg 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    · exact rg 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · have v := product_value result
    have dst : (resultRegion inv.cpu).base = (productOutput s site).base :=
      (inReg 10).trans (congrArg Crypto.Baseline.Region.base (product_output ptr e))
    have lhs : (leftRegion inv.cpu).base = (productLeft s site).base :=
      (inReg 11).trans (congrArg Crypto.Baseline.Region.base (product_left ptr e))
    have rhs : (rightRegion inv.cpu).base = (productRight s site).base :=
      (inReg 12).trans (congrArg Crypto.Baseline.Region.base (product_right ptr e))
    have cfg : (constantRegion inv.cpu).base = (productTable s).base :=
      (inReg 13).trans (congrArg Crypto.Baseline.Region.base (product_table ptr e))
    rw [limbs_octets last.memory, dst, lhs, rhs, cfg, cpu, limbs_octets same.memory,
      limbs_octets same.memory, limbs_octets same.memory, e.memory, spec.modulus] at v
    exact v
  · intro p noStack noOutput
    have stk : stackRegion thin = productStack s := by
      rw [← product_stack ptr e]
      rfl
    have dst : resultRegion thin = productOutput s site := by
      rw [← product_output ptr e]
      rfl
    have resultCell := frame p (by rwa [stk]) (by rwa [dst])
    exact resultCell.trans (congrArg (fun m : Arm64.Memory => m.cells p) e.memory)

end Discv5.Imported.Secp256k1PointAffine.RISCV64
