import ImportedProofs.Secp256k1Sign.InitReportARM64
import ImportedProofs.Secp256k1Sign.RecordChangeScopeARM64

namespace Discv5.Init.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.RecordBuild.ARM64
open Discv5.RecordChange.ARM64 (linear)
open Crypto.HMACSHA256.ARM64 (decodedEvents frameEnterEvents frameReturnEvents)
open Crypto.Baseline (BorrowScope AccessEvent EnvironmentAccess DataRace)

set_option maxRecDepth 49000
set_option maxHeartbeats 3700000

variable {f : Frame} {p : LeafPlan f} {g : TablePlan p} {label : SeedLabel}
    {s t : State} {a : Config} {l : LinkLayout} {scope : BorrowScope}
    {back key rc : Address}

def inRange (f : Frame) (d : DataAccess) :=
  Covered f.sp 2256 d.address d.bytes ∨
    d.write = false ∧ Covered f.config 152 d.address d.bytes

def contained (f : Frame) (tr : List InstructionObservation) :=
  ∀ e ∈ tr, Covered f.base extent e.pc 4 ∧ ∀ d ∈ e.accesses, inRange f d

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

theorem entry_range :
    contained f (events l f back key rc (.args .stage)) := by
  simp (config := {decide := true}) [events,contained,inRange,covered_add,covered_self,
    prologue,frame_enter,savedTrace,stackEvents,pairAccesses,linear,observation,
    BitVec.sub_eq_add_neg,BitVec.add_assoc,extent]

theorem exit_range :
    contained f (events l f back key rc .exit) := by
  simp (config := {decide := true}) [events,contained,inRange,covered_add,
    epilogue,frame_return,restoreTrace,stackEvents,pairAccesses,observation,offset,
    BitVec.add_assoc,extent]
theorem event_range (b : Block) : contained f (events l f back key rc b) := by
  cases b with
  | exit => exact exit_range
  | args e =>
    cases e
    case stage => exact entry_range
    all_goals simp (config := {decide := true}) [events,contained,inRange,covered_add,
      limitsTrace,identityTrace,setupData,subnetsData,lanData,timerData,Frame.stage,linear,observation,
      offset,BitVec.add_assoc,extent]
  | call e =>
    cases e <;> simp (config := {decide := true}) [events,contained,covered_add,
      observation,offset,site,extent]
  | _ =>
    simp (config := {decide := true}) [events,contained,covered_add,keyTrace,statusTrace,
      observation,linear,offset,BitVec.add_assoc,extent]

end Discv5.Init.ARM64
