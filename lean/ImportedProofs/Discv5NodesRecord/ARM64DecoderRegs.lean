import ImportedProofs.Discv5OnAddNode.ARM64DecoderRegs
import ImportedProofs.Discv5NodesRecord.ARM64Front

namespace Discv5.NodesRecord.ARM64
open Discv5.Baseline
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
    CPUProjection (x.writeReg64 r v) = (CPUProjection x).writeReg64 r v := by cases r <;> rfl

private theorem project_reg (x : State) (w : Width) (r : Reg) (v : Address) :
    CPUProjection (x.writeReg w r v) = (CPUProjection x).writeReg w r v := by
  cases w <;> cases r <;> rfl

private theorem project_mem (x : State) (m : Memory) : CPUProjection (x.setMem m) = CPUProjection x := rfl

private theorem project_pc (x : State) (p : Address) :
    CPUProjection (x.setPC p) = (CPUProjection x).setPC p := rfl

private theorem project_pstate (x : State) (p) :
    CPUProjection (x.setPState p) = (CPUProjection x).setPState p := rfl

private theorem project_advance (x : State) :
    CPUProjection x.advancePC = (CPUProjection x).advancePC := rfl

private theorem reg_eq (regs : CPUProjection s = CPUProjection t) (r : Reg) :
    s.readReg64 r = t.readReg64 r := by
  have h := congrArg (fun x => x.readReg64 r) regs
  exact h

open Discv5.Bucket.ARM64 (pushed stack)

private theorem invoke_regs (l : Layout) (base : Address) (regs : CPUProjection s = CPUProjection t) :
    CPUProjection (invoke l base s) = CPUProjection (invoke l base t) := by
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
    (regs : CPUProjection s = CPUProjection t) :
    CPUProjection a.decoder.cpu = CPUProjection b.decoder.cpu := by
  have pc : s.pc = t.pc := by have h := congrArg State.pc regs; exact h
  have initial : CPUProjection a.a = CPUProjection b.a := by
    obtain ⟨x,mx,hx⟩ := a.copySite.setup
    obtain ⟨y,my,hy⟩ := b.copySite.setup
    rw [hx,hy]
    have sp : s.sp = t.sp := by have h := congrArg State.sp regs; exact h
    have push : CPUProjection (pushed s 6) = CPUProjection (pushed t 6) := by
      simp only [pushed,stack,project_pc,project_write,project_mem,regs,sp,pc]
    have check : CPUProjection (checked l s) = CPUProjection (checked l t) := by
      simp only [checked,guarded,project_pc,project_write,project_pstate,reg_eq push,push,pc]
    have measuredEq : CPUProjection x = CPUProjection y := by
      rw [mx.shape,my.shape]
      split <;> simp only [measured,expanded,writePC,tested,project_pc,project_write,project_pstate,check,pc]
    simp only [handoff,update,headerState,project_pc,project_write,project_mem,measuredEq,pc]
  have start : b.a.pc = a.a.pc := by rw [a.copySite.pc,b.copySite.pc,pc]
  have link : Copy.ARM64.continuation b.a = Copy.ARM64.continuation a.a := by
    unfold Copy.ARM64.continuation
    rw [a.copySite.ret,b.copySite.ret,pc]
  have ca := a.copyEntry.cursor
  have cb := b.copyEntry.cursor
  have done := b.copied.1
  have ra := a.copied.2.1
  have rb := b.copied.2.1
  rw [start,link] at cb done
  rw [link] at rb
  rw [Copy.ARM64.size,a.copySite.len,Descriptor.lengthWord,d.source_count e.valid] at ca
  rw [Copy.ARM64.size,b.copySite.len,Descriptor.lengthWord,d.source_count f.valid] at cb
  have final := OnAddNode.ARM64.Paired.copied_regs ca cb rfl start initial (copy_input a b) a.copied.1 done ra rb rfl link
  rw [a.cpuAt,b.cpuAt,a.activation,b.activation,pc]
  exact invoke_regs l t.pc final

end Discv5.NodesRecord.ARM64
