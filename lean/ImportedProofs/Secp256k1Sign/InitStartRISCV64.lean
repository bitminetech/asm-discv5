import ImportedProofs.Secp256k1Sign.InitLaunchRISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64
open Crypto.RISCV64.SailPort

set_option maxRecDepth 44000
set_option maxHeartbeats 3600000

variable {s t : CPU} {f : Frame} {p : LeafPlan f} {a b : Config}

def atKey (u : CPU) := evalArgs keyArgs u

structure StartTrace where
  zero : ZeroTrace
  derive : List (List Access)

def StartAccess (p : LeafPlan f) (s : CPU) :=
  ∃ g : ZeroLoan p .stage (startCPU s),
    ∀ u tr, ZeroRun g 2096 u tr → Nonempty (KeyAccess p.link f (atKey u))

structure Started (p : LeafPlan f) (s u v : CPU) (a : Config) (tr : StartTrace) : Prop where
  launch : Launch p s a
  stage : ∃ g : ZeroLoan p .stage (startCPU s), ZeroRun g 2096 u tr.zero
  site : KeySite f (atKey u)
  input : Slice (atKey u).mem f.config 152 a.byte
  key : ∃ r : KeyAccess p.link f (atKey u), ∃ m, KeyCall.Return r.key r.env a (v,m) tr.derive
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
  obtain ⟨ys,v,z,runL,runR,doneL,doneR⟩ :=
    siteL.pair siteR p.space dataL dataR r q pub
  exact ⟨u,v.1,w,z.1,⟨xs,ys⟩,
    ⟨h,⟨g,x⟩,siteL,dataL,⟨r,v.2,runL⟩,doneL⟩,
    ⟨k,⟨j,y⟩,siteR,dataR,⟨q,z.2,runR⟩,doneR⟩⟩

end Discv5.Init.RISCV64
