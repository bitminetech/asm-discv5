import ImportedProofs.Secp256k1Sign.RecordChangeOutputRISCV64

import ImportedProofs.Secp256k1Sign.RecordChangeAppendRISCV64

namespace Discv5.RecordChange.RISCV64

open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.Baseline (Address)
open Discv5.EmitRecord.RISCV64
open Discv5.RecordBuild (Input stateAt)
open Discv5.RecordBuild.Change
open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

open Discv5.LogDistance.RISCV64 (link)
open Discv5.Bucket.RISCV64 (stackPointer)

variable {p : Placement} {base : Address} {actual : Nat} {s u : Machine}

structure Issued (p : Placement) (base : Address) (actual : Nat) (initial : Crypto.RISCV64.CPU) (s : Machine)
    (x : Input) (req : Request) (sk : Vector UInt8 32) (key : Fn)
    (buffer : Address) (used : Nat) (a : Publication p base actual s) : Prop where
  data : a.x = x
  request : a.req = req
  secret : a.sk = sk
  identity : a.key = key
  before : a.before = stateAt initial.mem (rootPtr initial)
  state : stateAddress p s = rootPtr initial
  bufferAddr : Action.RISCV64.buffer p s = buffer
  usedCount : Action.RISCV64.used p s = used
  ip : base = initial.pc + relative .emit
  stack : stackPointer s = RecordChange.RISCV64.frameSP initial
  back : link s = initial.pc + 126
  scratch : Action.RISCV64.argScratch s = initial.reg 10

variable {initial : Crypto.RISCV64.CPU} {x : Input} {req : Request} {sk : Vector UInt8 32}
    {key : Fn} {saved : StateBytes} {buffer : Address} {capacity used : Nat}

open Crypto.RISCV64 (CPU)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState readView readView_bytes)

private theorem mapped_header {layout : TranslatedMemory} {q : CPU} {live : Address → Prop}
    (mapped : VirtualState layout s q) (physical : ∀ a, p.physical a = layout.backing a)
    (visible : ∀ a, live a → layout.observed a)
    (addr : Address) (span : covers live addr 8) :
    Action.RISCV64.readWord p s addr = q.mem.read64 addr := by
  have word := SetEndpoint.RISCV64.mappedBytes_congr_at
    (m := view p s) (n := readView q.mem (fun _ => True) (fun _ => True)) addr 8 (by
      intro i hi
      simp only [view,physical]
      exact mapped.ram _ (visible _ (span i hi)))
  rw [readView_bytes,Crypto.RISCV64.SailPort.readValue_eight] at word
  exact word

theorem AtEmit.issue {q : CPU} {layout : TranslatedMemory} {live : Address → Prop}
    (h : AtEmit initial q x req sk saved buffer capacity used)
    (ip : base = initial.pc + relative .emit)
    (mapped : VirtualState layout s q) (physical : ∀ a, p.physical a = layout.backing a)
    (ctx : RecordBuild.Change.Context live (q.reg 10) buffer)
    (visible : ∀ a, live a → layout.observed a)
    (stateVisible : ∀ i < 2096, layout.observed (rootPtr initial + BitVec.ofNat 64 i))
    (access : EmitAccess p actual s base) (ordered : Ordered x)
    (valid : req.Valid) (val : key.val = ofBytesBE sk.toList)
    (room : 328 ≤ capacity - 24 - used)
    (separate : ∀ i < 2096, let a := stateAddress p s + BitVec.ofNat 64 i
      ¬privatePhysical p s (p.physical a) ∧ ¬outputPhysical p s (p.physical a)) :
    ∃ a : Publication p base actual s, Issued p base actual initial s x req sk key buffer used a := by
  have header := h.header.transfer (word := Action.RISCV64.readWord p s) ctx
    (mapped_header mapped physical visible)
  have arg : Action.RISCV64.argScratch s = q.reg 10 := by
    have eq : (s.regs.get? .x10).map id = some (q.reg 10) := mapped.regs.gprs 10
    rw [Option.map_id,id_eq] at eq
    rw [Action.RISCV64.argScratch,eq];rfl
  have top : stackPointer s = q.reg 2 := by
    have eq : (s.regs.get? .x2).map id = some (q.reg 2) := mapped.regs.gprs 2
    rw [Option.map_id,id_eq] at eq
    rw [stackPointer,eq];rfl
  have back : LogDistance.RISCV64.link s = q.reg 1 := by
    have eq : (s.regs.get? .x1).map id = some (q.reg 1) := mapped.regs.gprs 1
    rw [Option.map_id,id_eq] at eq
    rw [LogDistance.RISCV64.link,eq];rfl
  have state : stateAddress p s = rootPtr initial := by rw [stateAddress,stateField,arg];exact header.state
  have out : Action.RISCV64.buffer p s = buffer := by
    rw [Action.RISCV64.buffer,Action.RISCV64.scratchField,arg];exact header.out
  have cache : MappedCache p s q.mem := by
    intro i hi
    rw [state]
    simp only [view,physical]
    exact mapped.ram _ (stateVisible i hi)
  have size : Action.RISCV64.capacity p s = capacity := by
    rw [Action.RISCV64.capacity,out];exact header.size
  have count : Action.RISCV64.used p s = used := by
    rw [Action.RISCV64.used,Action.RISCV64.countField,out];exact header.count
  refine ⟨publish x req key sk (stateAt initial.mem (rootPtr initial)) saved q.mem cache access
    ordered valid val ?_ ?_ separate,?_⟩
  · rw [size,count];exact room
  · rw [size,count,state];exact h.resume
  · exact ⟨rfl,rfl,rfl,rfl,rfl,state,out,count,ip,top.trans h.stack,back.trans h.link,arg.trans h.arg⟩

end Discv5.RecordChange.RISCV64
