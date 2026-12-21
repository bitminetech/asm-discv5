import ImportedProofs.Secp256k1Sign.InitDeniedX86_64

namespace Discv5.Init.X86_64

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open Crypto.X86_64 (Event)
set_option maxRecDepth 44000
set_option maxHeartbeats 3600000
attribute [local irreducible] reference

variable {s t u v w z : Cpu} {f : Frame} {p : LeafPlan f} {a b : Config} {tr : StartTrace}
    {d e : Fn}

def atSecret (v : Cpu) := execute copyArgs (execute keyTest v)
def atExpand (u : Cpu) := execute decompressArgs u
def atHash (v : Cpu) := execute hashArgs v

structure PointTrace where
  copy : CopyTrace
  expand : List Event

def PointAccess (p : LeafPlan f) (v : Cpu) :=
  ∃ g : CopyLoan p .secret (atSecret v),
    ∀ u xs, CopyRun g 32 u xs → ∃ auth, ExpandAccess (invoke p.link f .decompress (atExpand u)) auth

structure PointRun (p : LeafPlan f) (s u v : Cpu) (a : Config) (d : Fn) (tr : PointTrace) : Prop where
  scalar : a.scalar = some d
  initial : SecretSite f (atSecret s) d
  config : Slice (byteView (atSecret s).mem) f.config 152 a.byte
  move : ∃ g : CopyLoan p .secret (atSecret s), CopyRun g 32 u tr.copy
  site : ExpandSite f (atExpand u) a d
  point : ∃ auth, ExpandAccess (invoke p.link f .decompress (atExpand u)) auth ∧
    Expand.Return (invoke p.link f .decompress (atExpand u)) v d auth tr.expand
  ready : HashSite f (atHash v) a d

theorem Started.valid (h : Started p s u v a tr) (isolation : Isolation p s)
    (ok : a.scalar = some d) :
    SecretSite f (atSecret v) d ∧ Slice (byteView (atSecret v).mem) f.config 152 a.byte := by
  obtain ⟨pos,mem,_⟩ := key_valid h.result.pos h.result.result ok p.rejectPC
  obtain ⟨_,keep,_⟩ := pos.copy_call
  refine ⟨h.result.valid ok p.rejectPC,?_⟩
  rw [atSecret,keep,mem]
  exact h.config isolation.config

theorem Started.points (h : Started p s u v a tr) (k : Started p t w z b tr)
    (isolation : Isolation p s) (other : Isolation p t)
    (pub : Public a b) (ok : a.scalar = some d) (valid : b.scalar = some e)
    (left : PointAccess p v) (right : PointAccess p z) :
    ∃ m n r q ts, PointRun p v m n a d ts ∧ PointRun p z r q b e ts := by
  obtain ⟨one,data⟩ := h.valid isolation ok
  obtain ⟨two,input⟩ := k.valid other valid
  obtain ⟨g,lend⟩ := left
  obtain ⟨j,give⟩ := right
  obtain ⟨m,r,xs,x,y,first,second⟩ := one.advance_pair two data input g j
  obtain ⟨auth,firstLoan⟩ := lend m xs x
  obtain ⟨more,secondLoan⟩ := give r xs y
  obtain ⟨ys,n,q,go,ran,r1,r2⟩ := first.pair second p.space pub ok valid firstLoan secondLoan
  exact ⟨m,n,r,q,⟨xs,ys⟩,
    ⟨ok,one,data,⟨g,x⟩,first,⟨auth,firstLoan,go⟩,r1⟩,
    ⟨valid,two,input,⟨j,y⟩,second,⟨more,secondLoan,ran⟩,r2⟩⟩

end Discv5.Init.X86_64
