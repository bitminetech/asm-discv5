import ImportedProofs.Secp256k1Sign.RecordChangeTransaction
import ImportedProofs.Secp256k1Sign.RecordChangeEmitRISCV64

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

structure Publication (p : Placement) (base : Address) (actual : Nat) (s : Machine) where
  x : Input
  req : Request
  key : Fn
  sk : Vector UInt8 32
  before : StateBytes
  saved : StateBytes
  memory : Arm64.Memory
  mapped : MappedCache p s memory
  entry : Entry p actual s base
  ordered : Ordered x
  valid : req.Valid
  val : key.val = ofBytesBE sk.toList
  room : 328 ≤ Action.RISCV64.capacity p s - 24 - Action.RISCV64.used p s
  resumed : Resume before saved x req.writes sk (Action.RISCV64.capacity p s) (Action.RISCV64.used p s)
    (stateAt memory (stateAddress p s)) 0
  separate : ∀ i < 2096, let a := stateAddress p s + BitVec.ofNat 64 i
    ¬privatePhysical p s (p.physical a) ∧ ¬outputPhysical p s (p.physical a)

variable {p : Placement} {base : Address} {actual : Nat} {s u : Machine}

def Publication.Done (a : Publication p base actual s) (t : Machine) (tr : Transcript) : Prop :=
  Completed base s t tr ∧ tr.length ≤ 3900 ∧
    ∃ bs, Published p s (action (Action.RISCV64.used p s) bs).reservation (bs.data.toList.map UInt8.toBitVec) t ∧
      Outcome a.x a.req a.sk a.key a.before (window (view p t).byteAt (stateAddress p s))
        (Action.RISCV64.used p s) (some (action (Action.RISCV64.used p s) bs))

theorem Publication.run (a : Publication p base actual s) : ∃ t tr, a.Done t tr := by
  obtain ⟨t,tr,exec,len,_⟩ := _root_.RISCV64.discv5_emit_record.equal.termination p actual s base a.entry
  obtain ⟨bs,sig,bytes,encoded,_,_,post⟩ := Resume.commit a.ordered a.valid a.val a.resumed rfl
  have finished := emit_completed a.entry exec a.mapped bytes encoded a.room
  refine ⟨t,tr,exec,len,bs,finished.1,post _ ?_⟩
  intro i hi
  obtain ⟨stack,actions⟩ := a.separate i hi
  refine Eq.trans ?_ (a.mapped i hi)
  exact congrArg (fun b => b.getD 0) (finished.2 _ stack actions)

theorem publish_pair (a : Publication p base actual s) (b : Publication p base actual u)
    (same : SamePublic p p s u) : ∃ t v tr, a.Done t tr ∧ b.Done v tr := by
  obtain ⟨t,left,one⟩ := a.run
  obtain ⟨v,right,two⟩ := b.run
  have eq := _root_.RISCV64.discv5_emit_record.equal.publicTrace p p actual actual s u base t v left right
    a.entry b.entry same one.1 two.1
  exact ⟨t,v,left,one,eq.symm ▸ two⟩

end Discv5.RecordChange.RISCV64
