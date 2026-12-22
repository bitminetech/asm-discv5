import ImportedProofs.Secp256k1Sign.InitTrailRISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (PeerPlatform VirtualState PeerWrite PeerLocalPath)
open Discv5.RecordChange.RISCV64 (Projected projection)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 57000
set_option maxHeartbeats 4900000
attribute [local irreducible] reference nodeId RecordBuild.reference RecordBuild.signature

variable {f : Frame} {p : LeafPlan f} {g : TablePlan p} {label : SeedLabel}
    {s t u v : CPU} {a b : Config} {m n : RegisterMachine} {d : Fn} {e : Edge}
variable {q : Boot g label a} {xs : History} {ys : Callees}

open Discv5.Imported
open Discv5.RecordBuild.RISCV64 (ReturnPath budget exitBlock)

def StartTrace.cost (tr : StartTrace) := tr.zero.length + tr.derive.length
def PointTrace.cost (tr : PointTrace) := tr.copy.length + tr.expand.length
def TableTrace.cost (tr : TableTrace) := tr.id.length + tr.key.length + tr.network.length
def TailTrace.cost (tr : TailTrace) := tr.copied.length + tr.cleared.length

def keyBudget := Crypto.Secp256k1.PublicKey.RISCV64.acceptedBound
def expandBudget := Crypto.Secp256k1.Decompress.RISCV64.stepBound

theorem Started.cost {tr} (h : Started p s u v a tr) :
    tr.cost ≤ 10482 + keyBudget := by
  obtain ⟨_,_,stage,_⟩ := h.stage
  obtain ⟨_,_,key⟩ := h.key
  exact Nat.add_le_add stage.2.1.le key.bound

theorem PointRun.cost {tr} (h : PointRun p s u v a d tr) :
    tr.cost ≤ 226 + expandBudget := by
  obtain ⟨_,_,move,_⟩ := h.move
  exact Nat.add_le_add move.2.1.le h.point.2.bound

theorem Setters.cost {z tr} (h : Setters g s a d z tr) : tr.cost ≤ 58097 := by
  obtain ⟨_,id⟩ := h.identity
  obtain ⟨_,key⟩ := h.key
  obtain ⟨_,net⟩ := h.endpoint
  exact Nat.add_le_add (Nat.add_le_add id.bound key.bound) net.bound

theorem Tail.cost {tr} (h : Tail p s a t tr) : tr.cost ≤ 1231156 := by
  cases h with
  | rollback => exact Nat.zero_le _
  | published _ _ _ copy _ _ fill =>
    obtain ⟨_,move,_⟩ := copy
    obtain ⟨_,clear,_⟩ := fill
    exact Nat.add_le_add move.2.1.le clear.2.1.le

noncomputable def buildBudget (p : LeafPlan f) (a : Config) :=
  match a.scalar with
  | none => 0
  | some d => budget p.link (a.record d)

def SignCharge (p : LeafPlan f) (a : Config) (tr : SignTrace) (steps : Nat) :=
  ∃ s d x, ∃ (site : BuildSite f s a d) (r : SignLoan p site x), ∃ v last j mid,
    let c := site.mount r.grant r.cpu r.input
    c.Scheduled r.env r.tick v last tr ∧
      ReturnPath p.layout p.copy p.link c.cpu c.entered x c.key r.env.peers j v mid last ∧
      steps = j + (exitBlock p.link).length - r.tick

theorem SignRun.cost {tr} (h : SignRun p s v a d tr) (ok : a.scalar = some d) :
    ∃ n, SignCharge p a tr n ∧ n ≤ buildBudget p a := by
  obtain ⟨x,r,last,scheduled,_⟩ := h.ran
  let call := h.site.mount r.grant r.cpu r.input
  obtain ⟨_,_,_,_,seen,_⟩ := scheduled.1
  obtain ⟨j,mid,path,lim⟩ := (seen.guarantees (call.entry r.env)).2.2.2
  refine ⟨_,⟨s,d,x,h.site,r,v,last,j,mid,scheduled,path,rfl⟩,?_⟩
  rw [buildBudget,ok]
  change _ ≤ budget p.link (a.record d)
  rw [← r.input]
  exact Nat.sub_le_iff_le_add'.mpr lim

end Discv5.Init.RISCV64
