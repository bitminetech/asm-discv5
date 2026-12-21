import ImportedProofs.Secp256k1Sign.InitSettersRISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open Discv5.RecordBuild (Input)
open Discv5.Baseline (Address)
open Discv5.RecordBuild.RISCV64 (InitGrant footprint statePtr workPtr Covered)

set_option maxRecDepth 49000
set_option maxHeartbeats 4600000
attribute [local irreducible] reference nodeId RecordBuild.reference RecordBuild.signature

variable {s t : CPU} {f : Frame} {p : LeafPlan f} {a b : Config} {d z : Fn} {x : Input}

abbrev SignTrace := List Crypto.RISCV64.Access

def afterBuild (v : CPU) := RecordBuild.RISCV64.exitState v

def Frame.slots (f : Frame) := f.sp
def savedSize : Nat := 104

def BorrowedOutside (scope : Crypto.Baseline.BorrowScope) (cpu : CPU) (q : Address) (n : Nat) :=
  ∀ i < n, let b := q + BitVec.ofNat 64 i
           scope.protected b ∧ ¬footprint (statePtr cpu) (workPtr cpu) b

structure SignLoan (p : LeafPlan f) (h : BuildSite f s a d) (x : Input) where
  input : x = a.record d
  grant : InitGrant p.link p.layout p.copy x
  cpu : grant.cpu = invoke p.link f .build s
  output : BorrowedOutside grant.scope grant.cpu f.output stateSize
  saved : BorrowedOutside grant.scope grant.cpu f.slots savedSize
  env : (h.mount grant cpu input).Environment
  tick : Nat

def SignAccess (p : LeafPlan f) (h : BuildSite f s a d) :=
  Nonempty (SignLoan p h (a.record d))

structure SignRun (p : LeafPlan f) (s v : CPU) (a : Config) (d : Fn) (tr : SignTrace) : Prop where
  site : BuildSite f s a d
  ran : ∃ x, ∃ r : SignLoan p site x, ∃ last,
    (site.mount r.grant r.cpu r.input).Scheduled r.env r.tick v last tr ∧
    Covered p.layout tr
  signed : Signed f (afterBuild v) a

theorem BuildSite.sign_pair (h : BuildSite f s a d) (k : BuildSite f t b z)
    (pub : Public a b) (ok : a.scalar = some d) (valid : b.scalar = some z)
    (left : SignAccess p h) (right : SignAccess p k) :
    ∃ u v tr, SignRun p s u a d tr ∧ SignRun p t v b z tr := by
  have both : Nonempty (SignLoan p k (a.record d)) := by
    rw [pub.inputs ok valid]
    exact right
  obtain ⟨r⟩ := left
  obtain ⟨q⟩ := both
  let first := h.mount r.grant r.cpu r.input
  let second := k.mount q.grant q.cpu q.input
  obtain ⟨u,v,m,n,tr,one,two,covered,signedL,signedR⟩ :=
    h.pair k pub ok valid first second r.env q.env r.tick q.tick r.cpu q.cpu rfl rfl rfl
  exact ⟨u,v,tr,⟨h,⟨_,r,m,one,covered⟩,signedL⟩,
    ⟨k,⟨_,q,n,two,covered⟩,signedR⟩⟩

end Discv5.Init.RISCV64
