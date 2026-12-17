import ImportedProofs.Discv5NodesRecord.ARM64CopySlot
import ImportedProofs.Discv5NodesRecord.ARM64Front

namespace Discv5.NodesRecord.ARM64
open Discv5.Baseline
open Discv5.ENRDecode.ARM64.Architectural (registers clean)
open Arm64 Crypto.ARM64.Imported
open Discv5.Bucket.ARM64 (Access continuation)
open Discv5.ENRDecode.ARM64 (Invocation ScheduledResult instructionCeiling)
open Discv5.Hash.ARM64 (stationary)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Discv5.OnAddNode (Target)

open Discv5.OnAddNode.ARM64 (reader)
open Discv5.ENRDecode (decompressKey verifySignature)

variable {l : Layout} {d : Descriptor l} {s : State} {images : Binding} {t : State}
    {e : FrontLoad d s images} {f : FrontLoad d t images}
    {ba bb : List Copy.ARM64.Observation} {ea eb : List InstructionObservation} {u w : State}

private theorem project_write (x : State) (r : Reg) (v : Address) :
    registers (x.writeReg64 r v) = (registers x).writeReg64 r v := by
  unfold registers
  rw [ENRDecode.ARM64.Architectural.write64]
  cases r <;> rfl

private theorem project_mem (x : State) (m : Memory) : registers (x.setMem m) = registers x := rfl

private theorem project_pc (x : State) (p : Address) :
    registers (x.setPC p) = (registers x).setPC p := rfl

private theorem project_pstate (x : State) (p) :
    registers (x.setPState p) = (registers x).setPState p := rfl

private theorem reg_eq (regs : registers s = registers t) (r : Reg) :
    s.readReg64 r = t.readReg64 r := by
  have h := congrArg (fun x => x.readReg64 r) regs
  rw [← ENRDecode.ARM64.Architectural.read64 s r,← ENRDecode.ARM64.Architectural.read64 t r]
  exact h

open Discv5.Bucket.ARM64 (pushed stack)

private theorem invoke_regs (l : Layout) (base : Address) (regs : registers s = registers t) :
    registers (invoke l base s) = registers (invoke l base t) := by
  simp only [invoke,project_pc,project_write,project_mem,regs]

open Discv5.OnAddNode (observeBytes)

theorem copy_input (a : Front e ba ea u) (b : Front f bb eb w) :
    OnAddNode.ARM64.Paired.BytesAgree a.a b.a d.wire.size := by
  intro i hi
  rw [a.copySite.src,b.copySite.src]
  have observed := a.copySite.event.trans b.copySite.event.symm
  have atByte := congrArg (fun xs => xs[i]?) observed
  simpa [observeBytes,List.getElem?_range,hi] using atByte

theorem decoder_regs (a : Front e ba ea u) (b : Front f bb eb w)
    (regs : registers s = registers t) :
    registers a.decoder.cpu = registers b.decoder.cpu := by
  have pc : s.pc = t.pc := by have h := congrArg State.pc regs; exact h
  have initial : registers a.a = registers b.a := by
    obtain ⟨x,mx,hx⟩ := a.copySite.setup
    obtain ⟨y,my,hy⟩ := b.copySite.setup
    rw [hx,hy]
    have sp : s.sp = t.sp := by have h := congrArg State.sp regs; exact h
    have push : registers (pushed s 6) = registers (pushed t 6) := by
      simp only [pushed,stack,project_pc,project_write,project_mem,regs,sp,pc]
    have check : registers (checked l s) = registers (checked l t) := by
      simp only [checked,guarded,project_pc,project_write,project_pstate,reg_eq push,push,pc]
    have measuredEq : registers x = registers y := by
      rw [mx.shape,my.shape]
      split <;> simp only [measured,expanded,writePC,tested,project_pc,project_write,project_pstate,check,pc]
    simp only [handoff,update,headerState,project_pc,project_write,project_mem,measuredEq,pc]
  have start : b.a.pc = a.a.pc := by rw [a.copySite.pc,b.copySite.pc,pc]
  have link : Copy.ARM64.continuation b.a = Copy.ARM64.continuation a.a := by
    unfold Copy.ARM64.continuation
    rw [a.copySite.ret,b.copySite.ret,pc]
  have ca := a.copyEntry.cursor
  have cb := b.copyEntry.cursor
  obtain ⟨_,left⟩ := clean_copy a.copyEntry a.copied
  obtain ⟨_,done⟩ := clean_copy b.copyEntry b.copied
  have ra := a.copied.2.1
  have rb := b.copied.2.1
  rw [start,link] at cb done
  rw [link] at rb
  rw [Copy.ARM64.size,a.copySite.len,Descriptor.lengthWord,d.source_count e.valid] at ca
  rw [Copy.ARM64.size,b.copySite.len,Descriptor.lengthWord,d.source_count f.valid] at cb
  have final := OnAddNode.ARM64.Paired.copied_regs (clean_cursor ca) (clean_cursor cb)
    rfl start initial (copy_input a b) left done ra rb rfl link
  rw [a.cpuAt,b.cpuAt,a.activation,b.activation,pc]
  exact invoke_regs l t.pc final

end Discv5.NodesRecord.ARM64
