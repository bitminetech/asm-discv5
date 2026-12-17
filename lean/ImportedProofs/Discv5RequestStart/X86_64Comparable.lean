import ImportedProofs.Discv5RequestStart.X86_64Contract
namespace Discv5.RequestStart.X86_64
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

variable {l : Layout} {i : Input} {a : Args} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {j : Fin 32}

variable {c : Driver l i a code initial}

open Discv5.NodeAdd.X86_64 (spillAddress)

structure Comparable (c : Driver l i a code initial)
    (d : Driver l i' a code other) : Prop where
  start : initial.rip = other.rip
  stack : initial.regs.rsp = other.regs.rsp
  first : vacant l (byteView initial.mem) = vacant l (byteView other.mem)
  encoding : ∀ j : Fin 32, (.message j) ∈ (script l (byteView initial.mem)) →
    (message l a (byteView initial.mem)).kind = (message l a (byteView other.mem)).kind ∧
    (message l a (byteView initial.mem)).sequence = (message l a (byteView other.mem)).sequence ∧
    (message l a (byteView initial.mem)).distances = (message l a (byteView other.mem)).distances
  choices : ∀ j : Fin 32, (.send j) ∈ (script l (byteView initial.mem)) →
    SendMessage.PublicChoice (packet l a i (byteView initial.mem)) (packet l a i' (byteView other.mem)) ∧ (c j).bind = (d j).bind

variable {i' : Input} {other s' t' : Cpu} {auth' : MsgFinish.X86_64.Authority}
variable {d : Driver l i' a code other}

theorem Comparable.order (same : Comparable c d) :
    (script l (byteView initial.mem)) = (script l (byteView other.mem)) := by
  rw [script,script,same.first]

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


end Discv5.RequestStart.X86_64
