import Proofs.Discv5NodesRecordRISCV64StageLoad
import Proofs.Discv5NodesRecordEffects
import Proofs.Discv5NodesRecordRISCV64StageCalls
import Proofs.Discv5NodesRecordRISCV64Stage
import ImportedProofs.Discv5NodesRecord.RISCV64Self
import ImportedProofs.Discv5NodesRecord.RISCV64Distance

namespace Discv5.NodesRecord.RISCV64
open Discv5.Baseline
open Discv5.ENRDecode (decompressKey verifySignature)
open Discv5.OnAddNode.RISCV64 (atBase)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.Bucket.RISCV64 (Placement view savedGpr)
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.NodeAdd.RISCV64 (Kept branchState)

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

variable {l : Layout} {d : Descriptor l} {p : Placement} {base : Address} {s u : Machine}

open Discv5.OnAddNode (RecordAt Published selected)

open Discv5.OnAddNode.RISCV64 (reader)
open Discv5.NodeAdd.RISCV64 (endpointPlacement)

variable {r : ENRDecode.CheckedRecord}

open Discv5.OnAddNode (Target)
open Discv5.NodeAdd.RISCV64 (copyPlacement copy_child_kept)
open Discv5.Copy.RISCV64 (pointer sourcePointer count output outputBacking)

set_option maxRecDepth 48000 in
set_option maxHeartbeats 4500000 in
theorem Checkpoint.stage_key (proof : Equal Copy.RISCV64.requirements)
    (resume : Checkpoint d p base s u r 105) (v : l.Valid)
    (h : HeaderEntry l p s base) (loan : ReturnLoad l p base s)
    (buffer : u.regs.get? .x20 = some l.view.base)
    (aligned : Sail.BitVec.access (childPC base .copy) 0 = 0#1)
    (distinct : ∀ a b, l.workspace.Contains a → l.view.Contains b → p.physical a = p.physical b → a = b)
    (apart : ∀ a b, FixedByte l a → l.view.Contains b → p.physical b ≠ p.physical a)
    (load : StageLoad l p s base) :
    let c := sendKey l base u
    Copy.RISCV64.Entry (copyPlacement p) (childPC base .copy) c ∧
    ∃ t trace, BodyReplay base (link s) u (keyTrace base) c ∧
      Copy.RISCV64.Call (childPC base .copy) c t trace ∧
      trace.length = Target.riscv64.copySteps 33 ∧
      Checkpoint d p base s t r 111 ∧ t.regs.get? .x20 = some l.view.base ∧
      Unchanged l (reader p t) (reader p u) ∧ StageEffect l .key (reader p u) (reader p t) := by
  intro c
  obtain ⟨path,kc⟩ := send_key (resume.ready h loan) resume.pc resume.work buffer aligned
  have args : c.regs.get? .x1 = some (sitePC base 111) ∧
      c.regs.get? .x10 = some (l.view.base+32#64) ∧ c.regs.get? .x11 = some (l.workspace.base+2296#64) ∧
      c.regs.get? .x12 = some 33#64 ∧ c.regs.get? .x20 = some l.view.base ∧
      scanFrame c = scanFrame u := by
    refine ⟨(read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _),?_,?_,?_,?_,?_⟩
    all_goals
      simp only [scanFrame,spare,c,sendKey,called]
      repeat rw [read_put_other _ _ _ _ (by decide)]
      repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    all_goals first | exact advance_value _ _ _ _ (by decide) | exact buffer
  obtain ⟨ret,dst,src,len,bufferAt,stable⟩ := args
  have before := after_local resume.live kc (show c.mem = u.mem from rfl)
  have keptIn : Retained l p base s c := ⟨resume.retained.cells⟩
  have saved : c.regs.get? .x2 = some l.childSP := (congrArg Prod.fst stable).trans resume.sp
  have pcIn : c.regs.get? .PC = some (childPC base .copy) := read_put _ _ _
  have entry : Copy.RISCV64.Entry (copyPlacement p) (childPC base .copy) c :=
    stage_access (f := .key) v h load keptIn before pcIn
      (by rw [Field.key_dest]; exact dst) (by rw [Field.key_source]; exact src) len saved ret
  refine ⟨entry,?_⟩
  have dest : pointer c = (Field.key.dest l).base := by simp [pointer,dst,Field.key_dest]
  have source : sourcePointer c = (Field.key.source l).base := by simp [sourcePointer,src,Field.key_source]
  have width : (Copy.RISCV64.count c).toNat = Field.key.width := by simp [Copy.RISCV64.count,len,Field.width]
  obtain ⟨t,trace,done,kept,steps,frame,data⟩ :=
    stage_run (l := l) (f := .key) (s := c) proof dest source width entry
  have outside (a : Address) (away : ∀ b, (Field.key.dest l).Contains b → p.physical b ≠ a) :
      t.mem[a.toNat]? = c.mem[a.toNat]? := by
    apply frame
    rintro ⟨i,bound,eq⟩
    have hit : (output c).Contains (pointer c + BitVec.ofNat 64 i) :=
      offset_in_region entry.outputFit bound
    have shape : output c = Field.key.dest l := by rw [output,dest,width]; rfl
    rw [shape] at hit
    exact away _ hit (BitVec.eq_of_toNat_eq eq.symm)
  have effect : StageEffect l .key (reader p u) (reader p t) := by
    refine ⟨data,?_⟩
    intro a hit safe
    apply congrArg (fun o : Option (BitVec 8) => o.getD 0) (outside (p.physical a) _)
    intro b inside eq
    exact safe ((distinct a b hit ((Field.key.dest_inside v).2 b inside) eq.symm).symm ▸ inside)
  have unchanged : Unchanged l (reader p t) (reader p u) := by
    intro a hit
    have fixed : FixedByte l a := hit
    apply congrArg (fun o : Option (BitVec 8) => o.getD 0) (outside (p.physical a) _)
    intro b inside eq
    exact apart a b fixed ((Field.key.dest_inside v).2 b inside) eq
  have retained : Retained l p base s t := by
    constructor
    intro a out
    refine (outside a ?_).trans (resume.retained.cells a out)
    intro b hit eq
    exact (out b eq.symm).work ((Field.key.dest_workspace v).2 b hit)
  have safety := proof.memorySafety
  simp only [Copy.RISCV64.requirements] at safety
  have ram := (safety _ _ _ _ _ entry done).2.2.2.2
  have live : Live p s t := ⟨before.1.trans (copy_child_kept kept),before.2.trans ram⟩
  have pc : t.regs.get? .PC = some (sitePC base 111) := by simpa [Copy.RISCV64.link,ret] using done.returns
  simp only [scanFrame,Prod.mk.injEq] at stable
  obtain ⟨sp,req,row,work,other⟩ := stable
  have same : spare t = spare c := by
    unfold spare
    rw [kept.protectedRegisters .x8 rfl,
      kept.protectedRegisters .x9 rfl,
      kept.protectedRegisters .x21 rfl,
      kept.protectedRegisters .x22 rfl,
      kept.protectedRegisters .x23 rfl,
      kept.protectedRegisters .x24 rfl,
      kept.protectedRegisters .x25 rfl,
      kept.protectedRegisters .x27 rfl,
      kept.protectedRegisters .x13 rfl,kept.protectedRegisters .x14 rfl]
  exact ⟨t,trace,path,done,steps,⟨resume.ok,effect.resident v resume.ok resume.resident,retained,
    pc,live,(kept.protectedRegisters .x2 rfl).trans (sp.trans resume.sp),
    (effect.endpoint v).trans resume.result,
    (kept.protectedRegisters .x26 rfl).trans (work.trans resume.work),
    (kept.protectedRegisters .x18 rfl).trans (req.trans resume.request),
    (kept.protectedRegisters .x19 rfl).trans (row.trans resume.lookup),resume.spareReady.of_eq (same.trans other)⟩,
    (kept.protectedRegisters .x20 rfl).trans bufferAt,unchanged,effect⟩

end Discv5.NodesRecord.RISCV64
