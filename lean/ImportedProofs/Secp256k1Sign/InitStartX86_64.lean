import ImportedProofs.Secp256k1Sign.InitLaunchX86_64

namespace Discv5.Init.X86_64

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (Event)

set_option maxRecDepth 44000
set_option maxHeartbeats 3600000

variable {s t : Cpu} {f : Frame} {p : LeafPlan f} {a b : Config}

def atKey (u : Cpu) := execute keyArgs u

structure StartTrace where
  zero : ZeroTrace
  derive : List Event

def KeyHeld {u : Cpu} (r : KeyAccess p.link f u) (q : Discv5.Baseline.Address) (n : Nat) :=
  ∀ i < n, let b := q + BitVec.ofNat 64 i
           r.scope.protected b ∧ ¬r.authority.writable b

structure KeyFence {u : Cpu} (r : KeyAccess p.link f u) : Prop where
  config : KeyHeld (p := p) r f.config 152
  output : KeyHeld (p := p) r f.output stateSize
  saved : KeyHeld (p := p) r (f.sp + 2168) 56
  text : KeyHeld (p := p) r f.base (bytes p.link).length

def StartAccess (p : LeafPlan f) (s : Cpu) :=
  ∃ g : ZeroLoan p .stage (startCPU s),
    ∀ u tr, ZeroRun g 2096 u tr → ∃ r : KeyAccess p.link f (atKey u), KeyFence (p := p) r

structure Started (p : LeafPlan f) (s u v : Cpu) (a : Config) (tr : StartTrace) : Prop where
  launch : Launch p s a
  stage : ∃ g : ZeroLoan p .stage (startCPU s), ZeroRun g 2096 u tr.zero
  site : KeySite f (atKey u)
  input : Slice (byteView (atKey u).mem) f.config 152 a.byte
  key : ∃ r : KeyAccess p.link f (atKey u), KeyFence (p := p) r ∧ KeyCall.Return (site.loan input r) r.env r.tick v tr.derive
  bound : tr.derive.length ≤ KeyCall.budget
  result : Keyed f v a

theorem Launch.pair (h : Launch p s a) (k : Launch p t b)
    (left : StartAccess p s) (right : StartAccess p t) (pub : Public a b) :
    ∃ u v w z tr, Started p s u v a tr ∧ Started p t w z b tr := by
  obtain ⟨g,stage⟩ := left
  obtain ⟨j,other⟩ := right
  obtain ⟨u,w,xs,x,y,siteL,siteR⟩ := h.stage.advance_pair k.stage g j
  obtain ⟨r,hr⟩ := stage u xs x
  obtain ⟨q,hq⟩ := other w xs y
  have dataL := h.key x
  have dataR := k.key y
  obtain ⟨ys,v,z,runL,runR,doneL,doneR,bound⟩ :=
    siteL.pair siteR p.space dataL dataR r q pub
  exact ⟨u,v,w,z,⟨xs,ys⟩,
    ⟨h,⟨g,x⟩,siteL,dataL,⟨r,hr,runL⟩,bound,doneL⟩,
    ⟨k,⟨j,y⟩,siteR,dataR,⟨q,hq,runR⟩,bound,doneR⟩⟩

end Discv5.Init.X86_64
