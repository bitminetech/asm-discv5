import ImportedProofs.Secp256k1Sign.WhoLookupRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeReturnRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)
open Discv5.RequestFind.RISCV64 (context slotData needle table statePointer stackPointer scratch)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxRecDepth 54000
set_option maxHeartbeats 5400000

def toLookup (l : LinkLayout) (s : CPU) :=
  entryState l .findRequest s.pc (openedState s)

def target (l : LinkLayout) (base : Addr) (e : Edge) := base + relative l e

theorem entry_shape (l : LinkLayout) (s : CPU) :
    let t := toLookup l s
    t.pc = target l s.pc .findRequest ∧ t.reg 1 = s.pc + 38 ∧
      t.reg 2 = frameSP s ∧ t.reg 26 = s.reg 10 ∧ t.reg 10 = s.reg 10 ∧
      t.reg 11 = s.reg 10 + 152 ∧ t.mem = saveFrame s := by
  have ready (u : CPU) (o : Opened s u) :
      let t := entryState l .findRequest s.pc u
      t.pc = target l s.pc .findRequest ∧ t.reg 1 = s.pc + 38 ∧
        t.reg 2 = frameSP s ∧ t.reg 26 = s.reg 10 ∧ t.reg 10 = s.reg 10 ∧
        t.reg 11 = s.reg 10 + 152 ∧ t.mem = saveFrame s := by
    have keep :
        let t := entryState l .findRequest s.pc u
        t.reg 1 = u.pc + 4#64 ∧ t.reg 2 = u.reg 2 ∧ t.reg 26 = u.reg 26 ∧
          t.reg 10 = u.reg 10 ∧ t.reg 11 = u.reg 11 := by
      simp (config := {decide := true}) [entryState,CPU.put,CPU.reg,CPU.advance]
    obtain ⟨link,sp,ctx,x,y⟩ := keep
    have mem : (entryState l .findRequest s.pc u).mem = u.mem := by simp [entryState,CPU.put]
    refine ⟨rfl,?_,sp.trans o.stack,ctx.trans o.scratch,x.trans o.context,y.trans o.needle,mem.trans o.memory⟩
    rw [link,o.pc,BitVec.add_assoc]
    rfl
  exact ready _ (open_frame s)

structure Launch (a : TranslatedMemory) (p : Placement) (l : LinkLayout)
    (s : CPU) (m : RegisterMachine) (i : Input) : Prop where
  view : VirtualState a m (toLookup l s)
  arg : s.reg 10 = i.layout.scratch.base
  find : RequestFind.RISCV64.Entry p m (target l s.pc .findRequest)
  state : statePointer p m = i.layout.state
  data : SearchView i (slotData p m) (RequestFind.RISCV64.request p m)

theorem Launch.loan {a : TranslatedMemory} {p : Placement} {l : LinkLayout}
    {s : CPU} {m : RegisterMachine} {i : Input} (h : Launch a p l s m i) :
    Lookup.EntryLoan p (target l s.pc .findRequest) (frameSP s) (s.pc + 38) i m := by
  obtain ⟨_,ret,stack,_,x,y,_⟩ := entry_shape l s
  have saved := h.view.regs.gprs 1
  have sp := h.view.regs.gprs 2
  have arg := h.view.regs.gprs 10
  have src := h.view.regs.gprs 11
  change (m.regs.get? .x1).map id = _ at saved
  change (m.regs.get? .x2).map id = _ at sp
  change (m.regs.get? .x10).map id = _ at arg
  change (m.regs.get? .x11).map id = _ at src
  simp only [Option.map_id,id_eq] at saved sp arg src
  refine ⟨h.find,?_,?_,?_,?_,?_,h.data⟩
  · rw [stackPointer,sp,Option.getD_some]
    exact stack
  · rw [link,saved,Option.getD_some]
    exact ret
  · rw [context,scratch,arg,Option.getD_some,x,h.arg]
    rfl
  · rw [needle,src,Option.getD_some,y,h.arg]
  · rw [table,h.state]

theorem exit_decoded (l : LinkLayout) :
    (block l .exit).map (fun op => aesInstruction (op.encoding.width,op.instr)) =
      RecordChange.RISCV64.exitOps.map (some ∘ ordinary) := by
  cases l <;> rfl

end Discv5.OnWhoareyou.RISCV64
