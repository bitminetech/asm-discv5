import ImportedProofs.Discv5OnNodes.X86_64Contract

noncomputable section
namespace Discv5.OnNodes.X86_64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu}
variable {n j : Nat} {q : Address}

open Bucket.X86_64 (read_write_word)

open OnAddNode.X86_64 (reader)
open EthLib.Serialization.Rlp (Item)
variable {image : ENRDecode.X86_64.LinkLayout} {x : Item}

variable {c : Driver l i d code initial}

open Discv5.NodeAdd.X86_64 (spillAddress)

structure Comparable (c : Driver l i d code initial)
    (c' : Driver l i d' code other) : Prop where
  start : initial.rip = other.rip
  stack : initial.regs.rsp = other.regs.rsp
  capacity : d.capacity = d'.capacity
  used : d.used = d'.used
  now : d.now = d'.now
  offsets : ∀ r : Word, r = 1 → field l i.query r ≠ 0#64 →
    OnPong.start (byteView initial.mem) (field l i.query r) =
      OnPong.start (byteView other.mem) (field l i.query r)

variable {d' : SendMessage.Input} {other s' t' u u' : Cpu}
variable {c' : Driver l i d' code other}

theorem local_trace (same : Comparable c c') :
    (startTrace initial) = (startTrace other) ∧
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

end Discv5.OnNodes.X86_64
