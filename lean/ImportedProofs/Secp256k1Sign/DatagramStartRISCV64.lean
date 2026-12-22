import ImportedProofs.Secp256k1Sign.DatagramRestoreRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeReturnRISCV64

namespace Discv5.OnDatagram.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)

open Discv5.Bucket.RISCV64 (Placement)
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxRecDepth 54000
set_option maxHeartbeats 5400000

def toEndpoint (l : LinkLayout) (s : CPU) :=
  entryState l .copyEndpoint s.pc (openedState s)

def target (l : LinkLayout) (base : Addr) (e : Edge) := base + relative l e

theorem entry_shape (l : LinkLayout) (s : CPU) :
    let t := toEndpoint l s
    t.pc = target l s.pc .copyEndpoint ∧ t.reg 1 = s.pc + 48 ∧
      t.reg 2 = frameSP s ∧ t.reg 26 = s.reg 10 ∧ t.reg 9 = s.reg 11 ∧ t.reg 10 = s.reg 10 + 32 ∧
      t.reg 11 = s.reg 11 + 16 ∧ t.reg 12 = 32 ∧ t.mem = saveFrame s := by
  have ready (u : CPU) (o : Opened s u) :
      let t := entryState l .copyEndpoint s.pc u
      t.pc = target l s.pc .copyEndpoint ∧ t.reg 1 = s.pc + 48 ∧
        t.reg 2 = frameSP s ∧ t.reg 26 = s.reg 10 ∧ t.reg 9 = s.reg 11 ∧ t.reg 10 = s.reg 10 + 32 ∧
        t.reg 11 = s.reg 11 + 16 ∧ t.reg 12 = 32 ∧ t.mem = saveFrame s := by
    have keep :
        let t := entryState l .copyEndpoint s.pc u
        t.reg 1 = u.pc + 4#64 ∧ t.reg 2 = u.reg 2 ∧ t.reg 26 = u.reg 26 ∧
          t.reg 9 = u.reg 9 ∧ t.reg 10 = u.reg 10 ∧ t.reg 11 = u.reg 11 ∧ t.reg 12 = u.reg 12 := by
      simp (config := {decide := true}) [entryState,CPU.put,CPU.reg,CPU.advance]
    obtain ⟨link,sp,ctx,event,x,y,z⟩ := keep
    have mem : (entryState l .copyEndpoint s.pc u).mem = u.mem := by simp [entryState,CPU.put]
    refine ⟨rfl,?_,sp.trans o.stack,ctx.trans o.scratch,event.trans o.event,
      x.trans o.destination,y.trans o.source,z.trans o.length,mem.trans o.memory⟩
    rw [link,o.pc,BitVec.add_assoc]
    rfl
  exact ready _ (open_frame s)

end Discv5.OnDatagram.RISCV64
