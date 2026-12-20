import ImportedProofs.Secp256k1Sign.RecordChangeCostARM64

namespace Discv5.RecordChange.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.RecordBuild (Input)
open Discv5.RecordBuild.Change
open Discv5.RecordBuild.ARM64 (Covered covered_add covered_self observation)
open Crypto.HMACSHA256.ARM64 (decodedEvents frameEnterEvents frameReturnEvents)

set_option maxRecDepth 46000
set_option maxHeartbeats 6800000

private def pairAccesses (write : Bool) (p : Address) : List DataAccess :=
  [⟨write, p, 8⟩, ⟨write, p + 8#64, 8⟩]

private def stackEvents (pc sp : Address) (write : Bool) (offsets : List Address) : List InstructionObservation :=
  match offsets with
  | [] => []
  | d :: rest => ⟨pc, pc + 4#64, sp, sp, pairAccesses write (sp + d)⟩ ::
      stackEvents (pc + 4#64) sp write rest

def savedTrace (pc sp frame : Address) : List InstructionObservation :=
  let dst := sp - frame
  ⟨pc, pc + 4#64, sp, dst, pairAccesses true dst⟩ ::
    ⟨pc + 4#64, pc + 8#64, dst, dst, []⟩ ::
    stackEvents (pc + 8#64) dst true [16#64, 32#64, 48#64, 64#64, 80#64]

def restoreTrace (pc sp frame link : Address) : List InstructionObservation :=
  stackEvents pc sp false [80#64, 64#64, 48#64, 32#64, 16#64] ++
    [⟨pc + 20#64, pc + 24#64, sp, sp + frame, pairAccesses false sp⟩,
     ⟨pc + 24#64, link, sp + frame, sp + frame, []⟩]

theorem frame_enter (p sp n : Address) : frameEnterEvents p sp n = savedTrace p sp n := rfl
theorem frame_return (p sp n back : Address) :
    frameReturnEvents p sp n back = restoreTrace p sp n back := rfl

def inRange (a : Addresses) (d : DataAccess) :=
  Covered (a.sp - 96) 96 d.address d.bytes ∨
  Covered (a.state + 104) 8 d.address d.bytes ∨
  d.write = false ∧ (Covered a.scratch 16 d.address d.bytes ∨ Covered a.event 48 d.address d.bytes)

def contained (a : Addresses) (tr : List InstructionObservation) :=
  ∀ e ∈ tr, Covered a.pc bytes.length e.pc 4 ∧ ∀ d ∈ e.accesses, inRange a d

variable {a : Addresses} {s : State} {x : Input} {req : Request} {sk : Vector UInt8 32}

theorem Positioned.opening (h : Positioned a x req sk s .enter) :
    contained a (observedBlock s .enter) := by
  rw [observedBlock,block,prepare_events s h.access,h.pc,h.stack,show s.readReg64 .x0 = a.scratch from h.inputs]
  simp (config := {decide := true}) [contained,inRange,covered_add,covered_self,prologue,frame_enter,savedTrace,
    stackEvents,pairAccesses,linear,observation,offset,BitVec.add_assoc]

theorem Positioned.closing (h : Positioned a x req sk s .exit) :
    contained a (observedBlock s .exit) := by
  rw [observedBlock,block,leave_events s h.access.1 h.access.2,h.pc,h.stack]
  simp (config := {decide := true}) [contained,inRange,covered_add,covered_self,frame_return,restoreTrace,
    stackEvents,pairAccesses,offset,BitVec.add_assoc]

end Discv5.RecordChange.ARM64
