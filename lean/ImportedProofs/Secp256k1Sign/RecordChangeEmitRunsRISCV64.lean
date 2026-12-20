import ImportedProofs.Secp256k1Sign.RecordChangeEmitAccessRISCV64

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

def publish (x : Input) (req : Request) (key : Fn) (sk : Vector UInt8 32)
    (before saved : StateBytes) (memory : Arm64.Memory) (mapped : MappedCache p s memory)
    (access : EmitAccess p actual s base)
    (ordered : Ordered x)
    (valid : req.Valid)
    (val : key.val = ofBytesBE sk.toList)
    (room : 328 ≤ Action.RISCV64.capacity p s - 24 - Action.RISCV64.used p s)
    (resumed : Resume before saved x req.writes sk (Action.RISCV64.capacity p s) (Action.RISCV64.used p s)
      (stateAt memory (stateAddress p s)) 0)
    (separate : ∀ i < 2096, let a := stateAddress p s + BitVec.ofNat 64 i
      ¬privatePhysical p s (p.physical a) ∧ ¬outputPhysical p s (p.physical a)) :
    Publication p base actual s :=
  ⟨x,req,key,sk,before,saved,memory,mapped,access.establish mapped resumed room,
    ordered,valid,val,room,resumed,separate⟩

theorem Publication.record_length (a : Publication p base actual s) :
    ∃ bs, wire a.x a.req.writes a.sk = some bs ∧ cachedLength p s = bs.size ∧ bs.size ≤ 300 :=
  emit_length a.mapped a.resumed

theorem Publication.public (a : Publication p base actual s) (b : Publication p base actual u)
    (release : wire a.x a.req.writes a.sk = wire b.x b.req.writes b.sk)
    (stack : stackPointer s = stackPointer u) (back : link s = link u)
    (root : stateAddress p s = stateAddress p u) (arg : Action.RISCV64.argScratch s = Action.RISCV64.argScratch u)
    (buffer : Action.RISCV64.buffer p s = Action.RISCV64.buffer p u)
    (used : Action.RISCV64.used p s = Action.RISCV64.used p u) : SamePublic p p s u := by
  obtain ⟨bs,one,left,_⟩ := a.record_length
  obtain ⟨cs,two,right,_⟩ := b.record_length
  rw [one,two] at release
  have len := left.trans ((congrArg ByteArray.size (Option.some.inj release)).trans right.symm)
  have capacity := a.entry.capacityHeader.trans b.entry.capacityHeader.symm
  exact ⟨stack,back,arg,root,len,buffer,capacity,used⟩

end Discv5.RecordChange.RISCV64
