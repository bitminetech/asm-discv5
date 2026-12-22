import ImportedProofs.Secp256k1Sign.WhoRestoreRISCV64
import ImportedProofs.Secp256k1Sign.WhoMatchRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.RequestFind.RISCV64 (OwnedPhysical)

set_option maxRecDepth 48000
set_option maxHeartbeats 3600000

structure Gate (s : CPU) (i : Input) (v : CPU) : Prop where
  pc : v.pc = s.pc + if (waiting i).isSome then 54 else 510
  sp : v.reg 2 = frameSP s
  saved : RecordChange.RISCV64.StackSaved s v
  work : v.reg 26 = i.layout.scratch.base
  slot : ∀ j, waiting i = some j → v.reg 9 = request i j
  pointer : v.mem.read64 (i.layout.scratch.base + 8) = i.layout.state

variable {a : TranslatedMemory} {p : Placement} {l : LinkLayout} {s t v : CPU}
  {i : Input} {m n : RegisterMachine} {xs : List RequestFind.RISCV64.Access}

private theorem reg_eq {z : Option Addr} {v : Addr} (eq : z.map id = some v) : z = some v := by
  rwa [Option.map_id] at eq

theorem fixed (l : LinkLayout) (s t : CPU) (i : Input) :
    (toLookup l s).reg 3 = s.reg 3 ∧ (toLookup l s).reg 4 = s.reg 4 ∧
    (dispatch i t).reg 3 = t.reg 3 ∧ (dispatch i t).reg 4 = t.reg 4 := by
  cases eq : find i <;>
    simp (config := {decide := true}) [toLookup,entryState,openedState,prepare,saves,savedRegs,
      arguments,dispatch,foundTest,pendingTest,eq,Instruction.step,CPU.advance,CPU.put,CPU.reg,CPU.write] <;>
    split <;> simp_all (config := {decide := true}) <;> split <;> simp (config := {decide := true})

theorem Launch.gate (start : Launch a p l s m i)
    (run : Lookup.Ran p (target l s.pc .findRequest) (frameSP s) (s.pc + 38) i m n xs)
    (view : VirtualState a n t) (check : Decision s.pc i t (dispatch i t))
    (ptr : (toLookup l s).mem.read64 (i.layout.scratch.base + 8) = i.layout.state)
    (outside : ∀ q, ((∃ b < 104, q = frameSP s + BitVec.ofNat 64 b) ∨
      (∃ b < 8, q = i.layout.scratch.base + 8 + BitVec.ofNat 64 b)) →
      a.observed q ∧ ¬OwnedPhysical p m (a.backing q)) :
    Gate s i (dispatch i t) := by
  obtain ⟨_,_,_,work,_,_,mem⟩ := entry_shape l s
  obtain ⟨_,stack,kept,ambient⟩ := run.abi
  have sp : n.regs.get? .x2 = some (t.reg 2) := reg_eq (view.regs.gprs 2)
  have w : n.regs.get? .x26 = some (t.reg 26) := reg_eq (view.regs.gprs 26)
  have old : m.regs.get? .x26 = some ((toLookup l s).reg 26) := reg_eq (start.view.regs.gprs 26)
  have gp : n.regs.get? .x3 = some (t.reg 3) := reg_eq (view.regs.gprs 3)
  have tp : n.regs.get? .x4 = some (t.reg 4) := reg_eq (view.regs.gprs 4)
  rw [ambient.registers .x3 (by decide)] at gp
  rw [ambient.registers .x4 (by decide)] at tp
  have stable (q : Addr) (off : a.observed q ∧ ¬OwnedPhysical p m (a.backing q)) :
      (dispatch i t).mem.read8 q = (toLookup l s).mem.read8 q := by
    rw [check.mem,← view.ram q off.1,← start.view.ram q off.1,run.safe.2 _ off.2]
  obtain ⟨g,h,x,y⟩ := fixed l s t i
  refine ⟨check.next,check.stack.trans ((Option.some.inj
    (sp.symm.trans (stack.trans start.find.stackReg))).trans start.loan.stack),⟨?_,?_,?_⟩,
    check.kept.trans ((Option.some.inj (w.symm.trans ((kept 11 (by decide)).trans old))).trans
      (work.trans start.arg)),?_,?_⟩
  · intro b hb
    rw [(RecordChange.RISCV64.open_frame s).memory]
    exact (stable _ (outside _ (.inl ⟨b,hb,rfl⟩))).trans
      (congrArg (fun z : Memory => z.read8 (frameSP s + BitVec.ofNat 64 b)) mem)
  · exact x.trans ((Option.some.inj (gp.symm.trans (reg_eq (start.view.regs.gprs 3)))).trans g)
  · exact y.trans ((Option.some.inj (tp.symm.trans (reg_eq (start.view.regs.gprs 4)))).trans h)
  · intro j active
    have hit := (waiting_iff.mp active).1
    exact (check.slot j hit).trans (pointer_slot hit)
  · rw [← ptr]
    apply Discv5.Reseed.RISCV64.read64_of_bytes
    intro b
    exact stable _ (outside _ (.inr ⟨b.val,b.isLt,rfl⟩))

theorem Gate.ignore (h : Gate s i v) (skip : waiting i = none)
    (even : s.reg 1 &&& ~~~(1#64) = s.reg 1) :
    let z := RecordChange.RISCV64.exitState v
    v.pc = s.pc + 510 ∧ reference i = [] ∧
    RecordChange.RISCV64.WrapperReturnABI s z ∧ z.mem = v.mem := by
  exact ⟨by rw [h.pc,skip]; rfl,ignored skip,
    RecordChange.RISCV64.finish_frame h.saved h.sp even⟩

end Discv5.OnWhoareyou.RISCV64
