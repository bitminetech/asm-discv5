import ImportedProofs.Secp256k1Sign.RecordChangeRoundRISCV64

namespace Discv5.RecordChange.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild (Input StateInput stateAt)
open Discv5.RecordBuild.Change
open Discv5.EntrySet.RISCV64
open Discv5.Bucket.RISCV64 (Placement savedGpr view)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)

set_option maxHeartbeats 4200000
set_option maxRecDepth 36000
attribute [local irreducible] toEndpoint toEntry

open Discv5.Baseline (Address)


open Discv5.RecordBuild.RISCV64 (statePtr)

def Progress (base : Address) (endpoint : Bool) (q s : CPU) (x : Input) (req : Request)
    (sk : Vector UInt8 32) (before saved : StateBytes) : Prop :=
    let t := afterSetter endpoint s
    let u := signingCall base t
    t.reg 2 = q.reg 2 ∧ t.mem = s.mem ∧ Pointers q t ∧
    ((full x req.writes = false ∧ t.pc = base + 102 ∧
        Dock base t u ∧
        BuildStart x req sk before saved u.mem (statePtr u)) ∨
     (full x req.writes = true ∧ t.pc = base + 138 ∧
        Rejection x req sk before saved (window t.mem.read8 (t.reg 18))))

variable {layout otherLayout : TranslatedMemory} {p : Placement} {c : Copy.RISCV64.Placement}
    {s t u v : CPU} {m n k d l w out : RegisterMachine} {x : Input} {req : Request}
    {sk other : Vector UInt8 32} {live keep : Address → Prop} {e : EntrySet.Entry}
    {snapshot : List Copy.RISCV64.Access}

theorem EntryRound.launch {rc tr}
    (loan : EntryLoan layout p c s m x e sk live)
    (r : EntryRound p s t k out x e sk rc tr)
    (one : VirtualState layout k (toEntry s.pc t)) (two : VirtualState layout out v) :
    Progress s.pc false t v x (.entry e) sk
      (stateAt s.mem (rootPtr s)) (window t.mem.read8 (tmpPtr s)) := by
  obtain ⟨ret,d⟩ := r.returned one two
  apply ret.advance d
  intro i hi
  simp only [window,view]
  have reg := ret.pointers.root.trans r.start.regs.2.2.2.1
  rw [reg,loan.physical,loan.save.physical]
  exact (two.ram _ (loan.save.visible i hi)).symm

theorem EndpointRound.launch {rc tr}
    (loan : EndpointLoan layout p c s m x req sk live)
    (r : EndpointRound p s t k out x req sk rc tr)
    (one : VirtualState layout k (toEndpoint s.pc t)) (two : VirtualState layout out v) :
    Progress s.pc true t v x req sk
      (stateAt s.mem (rootPtr s)) (window t.mem.read8 (tmpPtr s)) := by
  obtain ⟨ret,d⟩ := r.returned loan.endpoint one two
  apply ret.advance d
  intro i hi
  simp only [window,view]
  have reg := ret.pointers.root.trans r.start.regs.2.2.2.1
  rw [reg,loan.physical,loan.save.physical]
  exact (two.ram _ (loan.save.visible i hi)).symm

end Discv5.RecordChange.RISCV64
