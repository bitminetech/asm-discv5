import ImportedProofs.Secp256k1Sign.InitLeafPairX86_64
import ImportedProofs.Secp256k1Sign.InitMountX86_64
import ImportedProofs.Secp256k1Sign.InitExitX86_64

namespace Discv5.Init.X86_64

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.RecordBuild.Change (StateBytes)
open Discv5.Baseline (Address)

set_option maxRecDepth 42000
set_option maxHeartbeats 3000000
attribute [local irreducible] reference RecordBuild.reference

variable {s t : Cpu} {f : Frame} {p : LeafPlan f} {a b : Config} {one two : StateBytes}

def publishState (s : Cpu) := execute publishArgs (execute status s)

def clearState (s : Cpu) := execute clearArgs s

/-- Loans are needed only on the success path. The second loan is indexed by
    the actual completion of the prefix copy. -/
def PublicationAccess (p : LeafPlan f) (s : Cpu) :=
  s.regs.rax = 0 → ∃ g : CopyLoan p .publish (publishState s),
    ∀ u tr, CopyRun g 2096 u tr → Nonempty (ZeroLoan p .clear (clearState u))

structure TailTrace where
  copied : CopyTrace
  cleared : ZeroTrace

inductive Tail (p : LeafPlan f) (s : Cpu) (a : Config) : Cpu → TailTrace → Prop where
  | rollback (bad : s.regs.rax ≠ 0) :
      Tail p s a (execute status s) ⟨[],[]⟩
  | published {u v : Cpu} {xs ys}
      (good : s.regs.rax = 0)
      (start : Committing f (publishState s) a)
      (copy : CopyLoan p .publish (publishState s))
      (move : CopyRun copy 2096 u xs)
      (next : Clearing f (clearState u) a)
      (zero : ZeroLoan p .clear (clearState u))
      (fill : ZeroRun zero 243296 v ys) :
      Tail p s a (execute ok v) ⟨xs,ys⟩

theorem Signed.tails (h : Signed f s a) (k : Signed f t b) (pub : Public a b)
    (before : Untouched f s one) (prior : Untouched f t two)
    (left : PublicationAccess p s) (right : PublicationAccess p t) :
    ∃ u v tr, Tail p s a u tr ∧ Tail p t b v tr ∧
      Settled f u a one (s.regs.rax) ∧ Settled f v b two (t.regs.rax) := by
  have same : s.regs.rax = t.regs.rax := by rw [h.built.status,k.built.status,pub.status]
  by_cases good : s.regs.rax = 0
  · have good' := same.symm.trans good
    have x := committing h.pos h.built good p.leavePC
    have y := committing k.pos k.built good' p.leavePC
    obtain ⟨g,lend⟩ := left good
    obtain ⟨j,give⟩ := right good'
    obtain ⟨u,v,xs,move,moved,clear,other⟩ := x.advance_pair y g j
    obtain ⟨r⟩ := lend u xs move
    obtain ⟨q⟩ := give v xs moved
    obtain ⟨w,z,ys,fill,filled,endL,endR⟩ :=
      clear.advance_pair (one := one) (two := two) other r q
    exact ⟨_,_,_,.published good x g move clear r fill,
      .published good' y j moved other q filled,good.symm ▸ endL,good'.symm ▸ endR⟩
  · have bad : t.regs.rax ≠ 0 := fun eq => good (same.trans eq)
    exact ⟨_,_,_,.rollback good,.rollback bad,
      rolled_back h.pos h.built good before p.leavePC,rolled_back k.pos k.built bad prior p.leavePC⟩

end Discv5.Init.X86_64
