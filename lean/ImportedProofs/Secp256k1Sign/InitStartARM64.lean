import ImportedProofs.Secp256k1Sign.InitLaunchARM64

namespace Discv5.Init.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.ARM64.Linked

set_option maxRecDepth 44000
set_option maxHeartbeats 3600000

variable {s t : State} {f : Frame} {p : LeafPlan f} {a b : Config}

def atKey (u : State) := runDecoded keyArgs u

structure StartTrace where
  zero : ZeroTrace
  derive : List InstructionObservation

def StartAccess (p : LeafPlan f) (s : State) :=
  ∃ g : ZeroLoan p .stage (startCPU s),
    ∀ u tr, ZeroRun g 2096 u tr → Nonempty (KeyAccess p.link f (atKey u))

structure Started (p : LeafPlan f) (s u v : State) (a : Config) (tr : StartTrace) : Prop where
  launch : Launch p s a
  stage : ∃ g : ZeroLoan p .stage (startCPU s), ZeroRun g 2096 u tr.zero
  site : KeySite f (atKey u)
  input : Slice (atKey u).mem f.config 152 a.byte
  key : ∃ _r : KeyAccess p.link f (atKey u), KeyCall.Entry (f.target p.link .publicKey)
    (invoke p.link f .publicKey (atKey u)) a ∧
    KeyCall.Return (f.target p.link .publicKey) (invoke p.link f .publicKey (atKey u)) v a tr.derive
  bound : tr.derive.length ≤ KeyCall.budget
  result : Keyed f v a

theorem Launch.pair (h : Launch p s a) (k : Launch p t b)
    (left : StartAccess p s) (right : StartAccess p t) (pub : Public a b) :
    ∃ u v w z tr, Started p s u v a tr ∧ Started p t w z b tr := by
  obtain ⟨g,stage⟩ := left
  obtain ⟨j,other⟩ := right
  obtain ⟨u,w,xs,x,y,siteL,siteR⟩ := h.stage.advance_pair k.stage g j
  obtain ⟨r⟩ := stage u xs x
  obtain ⟨q⟩ := other w xs y
  have dataL := h.key x
  have dataR := k.key y
  obtain ⟨ys,v,z,runL,runR,doneL,doneR,bound⟩ :=
    siteL.pair siteR p.space dataL dataR r q pub
  exact ⟨u,v,w,z,⟨xs,ys⟩,
    ⟨h,⟨g,x⟩,siteL,dataL,⟨r,siteL.loan dataL r,runL⟩,bound,doneL⟩,
    ⟨k,⟨j,y⟩,siteR,dataR,⟨q,siteR.loan dataR q,runR⟩,bound,doneR⟩⟩

end Discv5.Init.ARM64
