import ImportedProofs.Secp256k1Sign.InitEntropyRunX86_64

namespace Discv5.Init.X86_64

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 47000
set_option maxHeartbeats 3900000
attribute [local irreducible] reference nodeId

variable {s t : Cpu} {f : Frame} {p : LeafPlan f} {a b : Config}
    {label : SeedLabel}

structure FrontAccess (p : LeafPlan f) (label : SeedLabel) (s : Cpu) (a : Config) : Prop where
  launch : Launch p s a
  isolation : Isolation p s
  start : StartAccess p s
  exit : canonical (Discv5.IDVerify.X86_64.CallerABI.returnPC s) = true
  point : ∀ u v tr, Started p s u v a tr → ∀ d, a.scalar = some d → PointAccess p v
  entropy : ∀ u v tr, Started p s u v a tr →
    ∀ m n d ts, PointRun p v m n a d ts → EntropyAccess p label m n a d

structure FrontStates where
  zero : Cpu
  key : Cpu
  secret : Cpu
  expand : Cpu
  hash : Cpu
  seed : Cpu

structure FrontTrace where
  start : StartTrace
  point : PointTrace
  entropy : EntropyTrace

structure Front (p : LeafPlan f) (label : SeedLabel) (s : Cpu) (a : Config)
    (d : Fn) (z : FrontStates) (tr : FrontTrace) : Prop where
  scalar : a.scalar = some d
  first : Started p s z.zero z.key a tr.start
  point : PointRun p z.key z.secret z.expand a d tr.point
  entropy : EntropyRun p label z.expand z.hash z.seed a d tr.entropy

def Refused (p : LeafPlan f) (s : Cpu) (a : Config) (u v : Cpu) (tr : StartTrace) :=
  a.scalar = none ∧ Started p s u v a tr ∧ Result s (rejectState v) (returned (rejectState v)) a

theorem FrontAccess.pair (h : FrontAccess p label s a) (k : FrontAccess p label t b)
    (pub : Public a b) :
    (∃ u v w z tr, Refused p s a u v tr ∧ Refused p t b w z tr) ∨
    (∃ d e y z tr, Front p label s a d y tr ∧ Front p label t b e z tr) := by
  obtain ⟨u,v,w,z,tr,x,y⟩ := h.launch.pair k.launch h.start k.start pub
  have valid := pub.validity
  cases first : a.scalar <;> cases second : b.scalar <;> rw [first,second] at valid
  · exact .inl ⟨u,v,w,z,tr,⟨first,x,x.invalid h.isolation first h.exit⟩,
      ⟨second,y,y.invalid k.isolation second k.exit⟩⟩
  · contradiction
  · contradiction
  · rename_i d e
    obtain ⟨m,n,r,q,ts,left,right⟩ := x.points y h.isolation k.isolation pub first second
      (h.point _ _ _ x d first) (k.point _ _ _ y e second)
    obtain ⟨i,j,o,l,ev,one,two⟩ := left.entropy_pair right
      (h.entropy _ _ _ x _ _ _ _ left) (k.entropy _ _ _ y _ _ _ _ right)
    exact .inr ⟨d,e,⟨u,v,m,n,i,j⟩,⟨w,z,r,q,o,l⟩,⟨tr,ts,ev⟩,
      ⟨first,x,left,one⟩,⟨second,y,right,two⟩⟩

end Discv5.Init.X86_64
