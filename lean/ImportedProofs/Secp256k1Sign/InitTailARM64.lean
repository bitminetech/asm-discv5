import ImportedProofs.Secp256k1Sign.InitLeafPairARM64
import ImportedProofs.Secp256k1Sign.InitMountARM64
import ImportedProofs.Secp256k1Sign.InitExitARM64

namespace Discv5.Init.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.RecordBuild.Change (StateBytes)
open Discv5.Baseline (Address)

set_option maxRecDepth 42000
set_option maxHeartbeats 3000000
attribute [local irreducible] reference RecordBuild.reference

variable {s t : State} {f : Frame} {p : LeafPlan f} {a b : Config} {one two : StateBytes}

def publishState (s : State) := runDecoded publishArgs (runDecoded status s)

def clearState (s : State) := runDecoded clearArgs s

/-- Loans are needed only on the success path. The second loan is indexed by
    the actual completion of the prefix copy. -/
def PublicationAccess (p : LeafPlan f) (s : State) :=
  s.readReg64 .x0 = 0 → ∃ g : CopyLoan p .publish (publishState s),
    ∀ u tr, CopyRun g 2096 u tr → Nonempty (ZeroLoan p .clear (clearState u))

structure TailTrace where
  copied : CopyTrace
  cleared : ZeroTrace

inductive Tail (p : LeafPlan f) (s : State) (a : Config) : State → TailTrace → Prop where
  | rollback (bad : s.readReg64 .x0 ≠ 0) :
      Tail p s a (runDecoded status s) ⟨[],[]⟩
  | published {u v : State} {xs ys}
      (good : s.readReg64 .x0 = 0)
      (start : Committing f (publishState s) a)
      (copy : CopyLoan p .publish (publishState s))
      (move : CopyRun copy 2096 u xs)
      (next : Clearing f (clearState u) a)
      (zero : ZeroLoan p .clear (clearState u))
      (fill : ZeroRun zero 243296 v ys) :
      Tail p s a (runDecoded ok v) ⟨xs,ys⟩

theorem Signed.tails (h : Signed f s a) (k : Signed f t b) (pub : Public a b)
    (before : Untouched f s one) (prior : Untouched f t two)
    (left : PublicationAccess p s) (right : PublicationAccess p t) :
    ∃ u v tr, Tail p s a u tr ∧ Tail p t b v tr ∧
      Settled f u a one (s.readReg64 .x0) ∧ Settled f v b two (t.readReg64 .x0) := by
  have same : s.readReg64 .x0 = t.readReg64 .x0 := by rw [h.built.status,k.built.status,pub.status]
  by_cases good : s.readReg64 .x0 = 0
  · have good' := same.symm.trans good
    have x := committing h.pos h.built good
    have y := committing k.pos k.built good'
    obtain ⟨g,lend⟩ := left good
    obtain ⟨j,give⟩ := right good'
    obtain ⟨u,v,xs,move,moved,clear,other⟩ := x.advance_pair y g j
    obtain ⟨r⟩ := lend u xs move
    obtain ⟨q⟩ := give v xs moved
    obtain ⟨w,z,ys,fill,filled,endL,endR⟩ :=
      clear.advance_pair (one := one) (two := two) other r q
    exact ⟨_,_,_,.published good x g move clear r fill,
      .published good' y j moved other q filled,good.symm ▸ endL,good'.symm ▸ endR⟩
  · have bad : t.readReg64 .x0 ≠ 0 := fun eq => good (same.trans eq)
    exact ⟨_,_,_,.rollback good,.rollback bad,
      rolled_back h.pos h.built good before,rolled_back k.pos k.built bad prior⟩

end Discv5.Init.ARM64
