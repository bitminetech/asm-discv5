import ImportedProofs.Discv5OnNodes.Parallel
import ImportedProofs.Discv5LookupAdvance.Choices
import ImportedProofs.Discv5LookupAdvance.X86_64Permit
namespace Discv5.LookupAdvance.X86_64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.X86_64
open SendMessage (Layout)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

variable {auth : MsgFinish.X86_64.Authority}
variable {c : Driver l i peers d code initial}

open Discv5.NodeAdd.X86_64 (spillAddress)

variable {r : Input}

structure ScanPublic (c : Driver l i peers d code initial)
    (c' : Driver l r peers' d' code other) : Prop where
  start : initial.rip = other.rip
  stack : initial.regs.rsp = other.regs.rsp
  keys : ScanAgreement i r
  capacity : i.capacity = r.capacity
  used : i.used = r.used
  choices : ∀ pos trial prior, (.request pos trial prior) ∈ route i →
    ∀ trial' prior', (.request pos trial' prior') ∈ route r →
    trial.kind = trial'.kind → trial.count = trial'.count →
    trial.distances = trial'.distances → trial.allocated = trial'.allocated →
    ∀ j, trial.allocated = some j →
      (feed l i peers (byteView initial.mem) d prior).sequence =
        (feed l r peers' (byteView other.mem) d' prior').sequence ∧
      SendMessage.PublicChoice (planned l i peers (byteView initial.mem) d pos trial prior)
        (planned l r peers' (byteView other.mem) d' pos trial' prior') ∧
      ∀ u u', ((c.request pos trial prior u) j).bind = ((c'.request pos trial' prior' u') j).bind

variable {peers' : Peers} {d' : SendMessage.Input} {other s' t' u u' : Cpu}
variable {c' : Driver l r peers' d' code other}

theorem scan_local (same : ScanPublic c c') :
    (startTrace initial l i) = (startTrace other l r) ∧
    (finishTrace initial) = (finishTrace other) := by
  have ptr := same.stack
  have localOp : observe (afterPush initial 6) (instructionAt 6) =
      observe (afterPush other 6) (instructionAt 6) := by
    change Access.mk (initial.rip + BitVec.ofNat 64 offsets[6]!) 4 none none =
      Access.mk (other.rip + BitVec.ofNat 64 offsets[6]!) 4 none none
    rw [same.start]
  rw [startTrace,startTrace,localOp]
  simp only [prologueTrace,prologueEvent,spillAddress,finishTrace,popTrace,popEvent,
    ptr,same.start,same.keys.slot,and_self]


end Discv5.LookupAdvance.X86_64
