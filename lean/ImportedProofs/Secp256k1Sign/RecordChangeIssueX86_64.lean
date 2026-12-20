import ImportedProofs.Secp256k1Sign.RecordChangeOutputX86_64

import ImportedProofs.Secp256k1Sign.RecordChangeAppendX86_64

namespace Discv5.RecordChange.X86_64

open X86
open Crypto.X86_64 (byteView)
open Discv5.Baseline (Address)
open Discv5.EmitRecord.X86_64
open Discv5.RecordBuild (Input stateAt)
open Discv5.RecordBuild.Change
open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {g : Grants} {actual : Nat} {s u : Cpu}

structure Issued (g : Grants) (actual : Nat) (initial : Cpu) (s : Cpu)
    (x : Input) (req : Request) (sk : Vector UInt8 32) (key : Fn)
    (buffer : Address) (used : Nat) (a : Publication g actual s) : Prop where
  data : a.x = x
  request : a.req = req
  secret : a.sk = sk
  identity : a.key = key
  before : a.before = stateAt (byteView initial.mem) (rootPtr initial)
  state : stateAddress s = rootPtr initial
  bufferAddr : Action.X86_64.buffer s = buffer
  usedCount : Action.X86_64.used s = used
  ip : s.rip = initial.rip - BitVec.ofNat 64 (distance .emit)
  stack : s.regs.rsp = initial.regs.rsp - 56 - 8
  back : continuation s = initial.rip + 126
  scratch : s.regs.rdi = initial.regs.rdi

variable {initial : Cpu} {x : Input} {req : Request} {sk : Vector UInt8 32}
    {key : Fn} {saved : StateBytes} {buffer : Address} {capacity used : Nat}

theorem AtEmit.issue (h : AtEmit initial s x req sk saved buffer capacity used)
    (access : EmitAccess g actual s) (ordered : Ordered x)
    (valid : req.Valid) (val : key.val = ofBytesBE sk.toList)
    (room : 328 ≤ capacity - 24 - used)
    (separate : ∀ i < 2096, let a := stateAddress s + BitVec.ofNat 64 i
      ¬LocalWrite s a ∧ ¬(actionBytes s).Contains a ∧ ¬(usedWord s).Contains a) :
    ∃ a : Publication g actual s, Issued g actual initial s x req sk key buffer used a := by
  have word : s.mem.readSize .q = (byteView s.mem).read64 := by
    funext a
    rw [Crypto.X86_64.byteView_read64]
  have header := h.header
  rw [← word] at header
  have state : stateAddress s = rootPtr initial := header.state
  have out : Action.X86_64.buffer s = buffer := header.out
  have size : Action.X86_64.capacity s = capacity := by
    rw [Action.X86_64.capacity,out];exact header.size
  have count : Action.X86_64.used s = used := by
    rw [Action.X86_64.used,Action.X86_64.countField,out];exact header.count
  refine ⟨publish x req key sk (stateAt (byteView initial.mem) (rootPtr initial)) saved access
    ordered valid val ?_ ?_ separate,?_⟩
  · rw [size,count];exact room
  · rw [size,count,state];exact h.resume
  · exact ⟨rfl,rfl,rfl,rfl,rfl,state,out,count,h.ip,h.stack,h.link,h.arg⟩

end Discv5.RecordChange.X86_64
