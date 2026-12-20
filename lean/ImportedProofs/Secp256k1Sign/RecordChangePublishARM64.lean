import ImportedProofs.Secp256k1Sign.RecordChangeTransaction
import ImportedProofs.Secp256k1Sign.RecordChangeEmitARM64

namespace Discv5.RecordChange.ARM64

open Arm64
open Discv5.Baseline (Address)
open Discv5.EmitRecord.ARM64
open Discv5.RecordBuild (Input stateAt)
open Discv5.RecordBuild.Change
open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

structure Publication (actual : Nat) (s : State) where
  x : Input
  req : Request
  key : Fn
  sk : Vector UInt8 32
  before : StateBytes
  saved : StateBytes
  entry : Entry actual s
  ordered : Ordered x
  valid : req.Valid
  val : key.val = ofBytesBE sk.toList
  room : 328 ≤ Action.ARM64.capacity s - 24 - Action.ARM64.used s
  resumed : Resume before saved x req.writes sk (Action.ARM64.capacity s) (Action.ARM64.used s)
    (stateAt s.mem (stateAddress s)) 0
  separate : ∀ i < 2096, let a := stateAddress s + BitVec.ofNat 64 i
    ¬LocalWrite s a ∧ ¬(actionBytes s).Contains a ∧ ¬(usedWord s).Contains a

variable {actual : Nat} {s u : State}

def Publication.Done (a : Publication actual s) (t : State) (tr : Transcript) : Prop :=
  Completed s t tr ∧ tr.length ≤ 2882 ∧
    ∃ bs, Published s (action (Action.ARM64.used s) bs) t ∧
      Outcome a.x a.req a.sk a.key a.before (stateAt t.mem (stateAddress s))
        (Action.ARM64.used s) (some (action (Action.ARM64.used s) bs))

theorem Publication.run (a : Publication actual s) : ∃ t tr, a.Done t tr := by
  obtain ⟨t,tr,exec,len,_⟩ := _root_.ARM64.discv5_emit_record.equal.termination actual s a.entry
  obtain ⟨bs,sig,bytes,encoded,_,_,post⟩ := Resume.commit a.ordered a.valid a.val a.resumed rfl
  have finished := emit_completed a.entry exec bytes encoded a.room
  refine ⟨t,tr,exec,len,bs,finished.1,post _ ?_⟩
  intro i hi
  obtain ⟨stack,actions,count⟩ := a.separate i hi
  exact Crypto.ARM64.Imported.read8_of_cell _ (finished.2 _ stack actions count)

theorem publish_pair (a : Publication actual s) (b : Publication actual u)
    (same : SamePublic s u) : ∃ t v tr, a.Done t tr ∧ b.Done v tr := by
  obtain ⟨t,left,one⟩ := a.run
  obtain ⟨v,right,two⟩ := b.run
  have eq := _root_.ARM64.discv5_emit_record.equal.publicTrace actual s u t v left right
    a.entry b.entry same one.1 two.1
  exact ⟨t,v,left,one,eq.symm ▸ two⟩

end Discv5.RecordChange.ARM64
