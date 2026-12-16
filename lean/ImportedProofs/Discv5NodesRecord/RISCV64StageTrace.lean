import ImportedProofs.Discv5NodesRecord.RISCV64DistanceTrace

namespace Discv5.NodesRecord.RISCV64
open Discv5.Baseline
open LeanRV64D Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view stack Access OrdinaryWordWrite savedGpr)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.ENRDecode.RISCV64 (Lane LinkedImage Finished Trace decoderBound)
open Crypto.RISCV64 (CPU)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Discv5.OnAddNode (Target)

open Discv5.OnAddNode.RISCV64 (reader)
open Discv5.ENRDecode (decompressKey verifySignature)
open Discv5.NodeAdd.RISCV64 (endpointPlacement)

variable {l : Layout} {d : Descriptor l} {p : Placement} {base : Address} {s : Machine} {linked : LinkedImage} {u t : Machine} {r : ENRDecode.CheckedRecord} {q : Request}


open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
variable {v y z : Machine} {w : WriteLoad d p base s} {w' : WriteLoad d p base t}

private theorem identifier_args (l : Layout) (base : Address) (u : Machine) :
    let c := sendIdentifier l base u
    c.regs.get? .x1 = some (sitePC base 105) ∧
      c.regs.get? .x10 = some l.view.base ∧
      c.regs.get? .x11 = some l.output.base ∧
      c.regs.get? .x12 = some 32#64 ∧ c.regs.get? .x2 = u.regs.get? .x2 := by
  intro c
  refine ⟨(read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _),?_,?_,?_,?_⟩
  all_goals
    simp only [c,sendIdentifier,called]
    repeat rw [read_put_other _ _ _ _ (by decide)]
    repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  all_goals exact advance_value _ _ _ _ (by decide)

private theorem identifier_public (l : Layout) (base : Address) {u v : Machine}
    (sp : u.regs.get? .x2 = v.regs.get? .x2) :
    Copy.RISCV64.SamePublic (sendIdentifier l base u) (sendIdentifier l base v) := by
  obtain ⟨ra,da,sa,na,pa⟩ := identifier_args l base u
  obtain ⟨rb,db,sb,nb,pb⟩ := identifier_args l base v
  refine ⟨?_,?_,?_,pa.trans (sp.trans pb.symm),?_⟩
  · simp [Copy.RISCV64.pointer,da,db]
  · simp [Copy.RISCV64.sourcePointer,sa,sb]
  · simp [Copy.RISCV64.count,na,nb]
  · simp [Copy.RISCV64.link,ra,rb]

private theorem key_args (l : Layout) (base : Address) (u : Machine) :
    let c := sendKey l base u
    c.regs.get? .x1 = some (sitePC base 111) ∧
      c.regs.get? .x10 = some (l.view.base+32#64) ∧
      c.regs.get? .x11 = some (l.workspace.base+2296#64) ∧
      c.regs.get? .x12 = some 33#64 ∧ c.regs.get? .x2 = u.regs.get? .x2 := by
  intro c
  refine ⟨(read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _),?_,?_,?_,?_⟩
  all_goals
    simp only [c,sendKey,called]
    repeat rw [read_put_other _ _ _ _ (by decide)]
    repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  all_goals exact advance_value _ _ _ _ (by decide)

private theorem key_public (l : Layout) (base : Address) {u v : Machine}
    (sp : u.regs.get? .x2 = v.regs.get? .x2) :
    Copy.RISCV64.SamePublic (sendKey l base u) (sendKey l base v) := by
  obtain ⟨ra,da,sa,na,pa⟩ := key_args l base u
  obtain ⟨rb,db,sb,nb,pb⟩ := key_args l base v
  refine ⟨?_,?_,?_,pa.trans (sp.trans pb.symm),?_⟩
  · simp [Copy.RISCV64.pointer,da,db]
  · simp [Copy.RISCV64.sourcePointer,sa,sb]
  · simp [Copy.RISCV64.count,na,nb]
  · simp [Copy.RISCV64.link,ra,rb]

theorem ForwardRun.stage_trace {ha hb : ForwardHistory}
    (sp : u.regs.get? .x2 = v.regs.get? .x2)
    (a : ForwardRun r w u ha y) (b : ForwardRun r w' v hb z) :
    ha.id = hb.id ∧ ha.key = hb.key := by
  obtain ⟨ea,ma,_,da,_,ka,_,_,sa,_⟩ := a
  obtain ⟨eb,mb,_,db,_,kb,_,_,sb,_⟩ := b
  have pair := RISCV64.discv5_copy.equal.publicTrace
  have abi := RISCV64.discv5_copy.equal.abi
  simp only [Copy.RISCV64.requirements] at pair abi
  have first := identifier_public l base sp
  have stack : ma.regs.get? .x2 = mb.regs.get? .x2 := by
    rw [(abi _ _ _ _ _ ea da).2.1,(abi _ _ _ _ _ eb db).2.1]
    exact first.stack
  exact ⟨(pair _ _ _ _ _ _ _ _ ea eb first da db).1,
    (pair _ _ _ _ _ _ _ _ ka kb (key_public l base stack) sa sb).1⟩

end Discv5.NodesRecord.RISCV64
