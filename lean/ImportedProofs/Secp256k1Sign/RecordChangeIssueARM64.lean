import ImportedProofs.Secp256k1Sign.RecordChangeOutputARM64

import ImportedProofs.Secp256k1Sign.RecordChangeAppendARM64

namespace Discv5.RecordChange.ARM64

open Arm64
open Discv5.Baseline (Address)
open Discv5.EmitRecord.ARM64
open Discv5.RecordBuild (Input stateAt)
open Discv5.RecordBuild.Change
open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {actual : Nat} {s u : State}

structure Issued (actual : Nat) (initial : State) (s : State)
    (x : Input) (req : Request) (sk : Vector UInt8 32) (key : Fn)
    (buffer : Address) (used : Nat) (a : Publication actual s) : Prop where
  data : a.x = x
  request : a.req = req
  secret : a.sk = sk
  identity : a.key = key
  before : a.before = stateAt initial.mem (rootPtr initial)
  state : stateAddress s = rootPtr initial
  bufferAddr : Action.ARM64.buffer s = buffer
  usedCount : Action.ARM64.used s = used
  ip : s.pc = initial.pc - BitVec.ofNat 64 (distance .emit)
  stack : s.sp = initial.sp - 96
  back : continuation s = initial.pc + 152
  scratch : s.readReg64 .x0 = initial.readReg64 .x0

variable {initial : State} {x : Input} {req : Request} {sk : Vector UInt8 32}
    {key : Fn} {saved : StateBytes} {buffer : Address} {capacity used : Nat}

theorem AtEmit.issue (h : AtEmit initial s x req sk saved buffer capacity used)
    (access : EmitAccess actual s) (ordered : Ordered x)
    (valid : req.Valid) (val : key.val = ofBytesBE sk.toList)
    (room : 328 ≤ capacity - 24 - used)
    (separate : ∀ i < 2096, let a := stateAddress s + BitVec.ofNat 64 i
      ¬LocalWrite s a ∧ ¬(actionBytes s).Contains a ∧ ¬(usedWord s).Contains a) :
    ∃ a : Publication actual s, Issued actual initial s x req sk key buffer used a := by
  have header := h.header
  have state : stateAddress s = rootPtr initial := header.state
  have out : Action.ARM64.buffer s = buffer := header.out
  have size : Action.ARM64.capacity s = capacity := by
    rw [Action.ARM64.capacity,out];exact header.size
  have count : Action.ARM64.used s = used := by
    rw [Action.ARM64.used,Action.ARM64.countField,out];exact header.count
  refine ⟨publish x req key sk (stateAt initial.mem (rootPtr initial)) saved access
    ordered valid val ?_ ?_ separate,?_⟩
  · rw [size,count];exact room
  · rw [size,count,state];exact h.resume
  · exact ⟨rfl,rfl,rfl,rfl,rfl,state,out,count,h.ip,h.stack,h.link,h.arg⟩

end Discv5.RecordChange.ARM64
