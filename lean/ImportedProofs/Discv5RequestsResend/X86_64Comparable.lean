import ImportedProofs.Discv5RequestsResend.X86_64Contract
namespace Discv5.RequestsResend.X86_64
open RequestDispatch
open Reply (upper)
open RequestDispatch.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {a : Fin 32} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {j : Fin 32}

variable {c : Driver l i a code initial}

open Discv5.NodeAdd.X86_64 (spillAddress)

structure Comparable (c : Driver l i a code initial)
    (d : Driver l i' a code other) : Prop where
  start : initial.rip = other.rip
  stack : initial.regs.rsp = other.regs.rsp
  flags : ∀ j : Fin 32, marker (byteView initial.mem) l j.val = marker (byteView other.mem) l j.val
  nodes : ∀ j, pair (byteView initial.mem) l j a 0 = pair (byteView other.mem) l j a 0
  endpoints : ∀ j, pair (byteView initial.mem) l j a 72 = pair (byteView other.mem) l j a 72
  encoding : ∀ j : Fin 32, (.message j) ∈ (script l (byteView initial.mem) a) →
    (wireAt (byteView initial.mem) l j.val).kind = (wireAt (byteView other.mem) l j.val).kind ∧
    (wireAt (byteView initial.mem) l j.val).sequence = (wireAt (byteView other.mem) l j.val).sequence ∧
    (wireAt (byteView initial.mem) l j.val).distances = (wireAt (byteView other.mem) l j.val).distances
  choices : ∀ j : Fin 32, (.send j) ∈ (script l (byteView initial.mem) a) →
    SendMessage.PublicChoice ((issue l (byteView initial.mem) a i j).input) ((issue l (byteView other.mem) a i' j).input) ∧ (c j).bind = (d j).bind

variable {i' : Input} {other s' t' : Cpu} {auth' : MsgFinish.X86_64.Authority}
variable {d : Driver l i' a code other}

theorem Comparable.order (same : Comparable c d) :
    (script l (byteView initial.mem) a) = (script l (byteView other.mem) a) := by
  have one (j : Fin 32) : visit l (byteView initial.mem) a j = visit l (byteView other.mem) a j := by
    rw [visit,visit,same.flags j,same.nodes j,same.endpoints j]
  have go (n : Nat) : visits l (byteView initial.mem) a n = visits l (byteView other.mem) a n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [visits,visits,ih]
      split
      · rw [one]
      · rfl
  rw [script,script,go]

theorem local_trace (same : Comparable c d) :
    (startTrace initial l) = (startTrace other l) ∧
    (finishTrace initial) = (finishTrace other) := by
  have ptr := same.stack
  have localOp : observe (afterPush initial 6) (instructionAt 6) =
      observe (afterPush other 6) (instructionAt 6) := by
    change Access.mk (initial.rip + BitVec.ofNat 64 offsets[6]!) 4 none none =
      Access.mk (other.rip + BitVec.ofNat 64 offsets[6]!) 4 none none
    rw [same.start]
  rw [startTrace,startTrace,localOp]
  simp only [prologueTrace,prologueEvent,spillAddress,finishTrace,popTrace,popEvent,
    ptr,same.start,and_self]


end Discv5.RequestsResend.X86_64
