import ImportedProofs.Secp256k1Sign.InitFrameRISCV64
import ImportedProofs.Secp256k1Sign.InitCopyRISCV64
import ImportedProofs.Secp256k1Sign.InitZeroRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeProjectionRISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)
open Discv5.RecordChange.RISCV64 (projection Projected project copy_projection)

set_option maxRecDepth 32000
set_option maxHeartbeats 2500000

variable {l : LinkLayout} {f : Frame} {e : Edge} {s t : CPU} {k : Nat}
  {layout : TranslatedMemory} {m n : RegisterMachine} {ordinary : Addr → Prop}

abbrev After (f : Frame) (e : Edge) (t : CPU) := At f t (site e + 4)

theorem zero_projection {p : StoreBE.RISCV64.Placement} {base tr}
    (entry : Zero.RISCV64.Entry p ordinary base m) (run : Zero.RISCV64.Completed base m n tr)
    (v : VirtualState layout m s) : Projected layout ordinary m n s := by
  obtain ⟨kept,pc⟩ := _root_.RISCV64.discv5_zero.equal.abi _ _ _ _ _ _ entry run
  have ram := (_root_.RISCV64.discv5_zero.equal.memorySafety _ _ _ _ _ _ entry run).2.1
  have system : SystemRegistersAgree m n := by
    intro r outside
    apply kept.regs
    cases r <;> first | rfl | exact False.elim (by revert outside; decide)
  exact project v pc (Discv5.RISCV64.RegisterSlots.zero entry run)
    (kept.regs _ rfl) (kept.regs _ rfl) system ram ⟨kept.effects,kept.tags,kept.choice,kept.counter⟩

theorem At.invoke_fixed (h : At f s (site e)) : Fixed f (invoke l f e s) := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals simp (config := {decide := true}) [invoke,entryState,CPU.put,CPU.reg]
  · exact h.stack
  · exact h.config
  · exact h.stage
  · exact h.output

theorem resume (h : At f s (site e))
    (before : VirtualState layout m (invoke l f e s))
    (after : VirtualState layout n t)
    (pc : n.regs.get? .PC = some (StoreBE.RISCV64.link m))
    (stack : n.regs.get? .x2 = m.regs.get? .x2)
    (config : n.regs.get? .x9 = m.regs.get? .x9)
    (stage : n.regs.get? .x18 = m.regs.get? .x18)
    (output : n.regs.get? .x19 = m.regs.get? .x19) : After f e t := by
  have preserve (r : Reg) (eq : readGpr n r = readGpr m r) :
      t.reg r = (invoke l f e s).reg r :=
    Option.some.inj ((after.regs.gprs r).symm.trans (eq.trans (before.regs.gprs r)))
  have fixed := h.invoke_fixed (l := l)
  refine ⟨⟨(preserve 2 (congrArg (Option.map id) stack)).trans fixed.stack,
    (preserve 9 (congrArg (Option.map id) config)).trans fixed.config,
    (preserve 18 (congrArg (Option.map id) stage)).trans fixed.stage,
    (preserve 19 (congrArg (Option.map id) output)).trans fixed.output⟩,?_⟩
  have link := before.regs.gprs 1
  change (m.regs.get? .x1).map id = some ((invoke l f e s).reg 1) at link
  rw [Option.map_id,id_eq,h.link] at link
  have ret := Option.some.inj (after.regs.pc.symm.trans pc)
  rw [StoreBE.RISCV64.link,link] at ret
  exact ret

theorem Zeroed.after {p : StoreBE.RISCV64.Placement} {base tr}
    (h : At f s (site e)) (before : VirtualState layout m (invoke l f e s))
    (entry : Zero.RISCV64.Entry p ordinary base m) (done : Zeroed k p base m n tr) :
    let t := projection layout n (invoke l f e s)
    Projected layout ordinary m n (invoke l f e s) ∧ After f e t := by
  have projected := zero_projection entry done.1 before
  obtain ⟨kept,pc⟩ := _root_.RISCV64.discv5_zero.equal.abi _ _ _ _ _ _ entry done.1
  exact ⟨projected,resume h before projected.mapped pc (kept.regs _ rfl) (kept.regs _ rfl)
    (kept.regs _ rfl) (kept.regs _ rfl)⟩

theorem Copied.after {p : Copy.RISCV64.Placement} {base tr}
    (h : At f s (site e)) (before : VirtualState layout m (invoke l f e s))
    (entry : Copy.RISCV64.Entry p base m) (done : Copied k p base m n tr) :
    let t := projection layout n (invoke l f e s)
    Projected layout p.ordinary m n (invoke l f e s) ∧ After f e t ∧
      t.reg 10 = s.reg 10 + s.reg 12 := by
  have projected := copy_projection entry done.1 before
  obtain ⟨kept,stack,pc⟩ := _root_.RISCV64.discv5_copy.equal.abi _ _ _ _ _ entry done.1
  refine ⟨projected,resume h before projected.mapped pc stack (kept.protectedRegisters _ rfl)
    (kept.protectedRegisters _ rfl) (kept.protectedRegisters _ rfl),?_⟩
  have result := (_root_.RISCV64.discv5_copy.equal.reference _ _ _ _ _ entry done.1).2
  have x := before.regs.gprs 10
  have y := before.regs.gprs 12
  change (m.regs.get? .x10).map id = some ((invoke l f e s).reg 10) at x
  change (m.regs.get? .x12).map id = some ((invoke l f e s).reg 12) at y
  rw [Option.map_id,id_eq] at x y
  rw [Copy.RISCV64.pointer,Copy.RISCV64.count,x,y] at result
  have out := projected.mapped.regs.gprs 10
  change (n.regs.get? .x10).map id = _ at out
  rw [Option.map_id,id_eq,result] at out
  refine (Option.some.inj out.symm).trans ?_
  simp (config := {decide := true}) [invoke,entryState,CPU.put,CPU.reg]

end Discv5.Init.RISCV64
