import ImportedProofs.Secp256k1Sign.InitSignKeepX86_64

namespace Discv5.Init.X86_64

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 48000
set_option maxHeartbeats 4500000
attribute [local irreducible] reference nodeId RecordBuild.reference RecordBuild.signature

variable {f : Frame} {p : LeafPlan f} {g : TablePlan p} {label : SeedLabel}
    {s t : Cpu} {a b : Config} {d e : Fn}

structure StageAccess (g : TablePlan p) (label : SeedLabel) (s : Cpu) (a : Config) : Prop where
  front : FrontAccess p label s a
  pool : Pool s.mem.read f.pool
  apart : ∀ i < labels.length, Outside s (f.pool + BitVec.ofNat 64 i)
  labelsSafe : ∀ d u xs, Front p label s a d u xs → FrontSpace p label a u f.pool labels.length
  setters : ∀ d u xs, Front p label s a d u xs → SetterAccess g (atIdentity u.seed)
  signer : ∀ d u xs, Front p label s a d u xs → ∀ z ts,
    ∀ r : Setters g (atIdentity u.seed) a d z ts, SignAccess p r.record
  output : ∀ d u z v xs ts tr, StagedRun g label s a d u z v xs ts tr →
    StageSpace g label a u z f.output stateSize
  slots : ∀ d u z v xs ts tr, StagedRun g label s a d u z v xs ts tr →
    StageSpace g label a u z f.slots savedSize
  publication : ∀ d u z v xs ts tr, StagedRun g label s a d u z v xs ts tr →
    PublicationAccess p (afterBuild v)

structure StageStates where
  front : FrontStates
  table : TableStates
  sign : Cpu

structure StageTrace where
  front : FrontTrace
  table : TableTrace
  sign : SignTrace
  tail : TailTrace

structure Transaction (g : TablePlan p) (label : SeedLabel) (s : Cpu) (a : Config) (d : Fn)
    (z : StageStates) (out : Cpu) (tr : StageTrace) : Prop where
  run : StagedRun g label s a d z.front z.table z.sign tr.front tr.table tr.sign
  tail : Tail p (afterBuild z.sign) a out tr.tail
  post : Settled f out a (resultBytes s s) ((afterBuild z.sign).regs.rax)

theorem StageAccess.pair (h : StageAccess g label s a) (k : StageAccess g label t b)
    (pub : Public a b) :
    (∃ u v w z tr, Refused p s a u v tr ∧ Refused p t b w z tr) ∨
    (∃ d e u v w z tr, Transaction g label s a d u v tr ∧
      Transaction g label t b e w z tr) := by
  rcases h.front.pair k.front pub with rejected | ⟨d,e,u,w,xs,x,y⟩
  · exact .inl rejected
  have poolL := x.pool h.front (h.labelsSafe _ _ _ x) h.apart h.pool
  have poolR := y.pool k.front (k.labelsSafe _ _ _ y) k.apart k.pool
  obtain ⟨m,n,ts,one,two⟩ := x.entropy.ready.setters y.entropy.ready pub x.scalar y.scalar
    x.entropy.data y.entropy.data poolL poolR (h.setters _ _ _ x) (k.setters _ _ _ y)
  obtain ⟨r,q,tr,left,right⟩ := one.record.sign_pair two.record pub x.scalar y.scalar
    (h.signer _ _ _ x _ _ one) (k.signer _ _ _ y _ _ two)
  have first : StagedRun g label s a d u m r xs ts tr := ⟨x,one,left⟩
  have second : StagedRun g label t b e w n q xs ts tr := ⟨y,two,right⟩
  obtain ⟨v,z,ys,tailL,tailR,lastL,lastR⟩ := left.signed.tails right.signed pub
    (first.output h.front (h.output _ _ _ _ _ _ _ first))
    (second.output k.front (k.output _ _ _ _ _ _ _ second))
    (h.publication _ _ _ _ _ _ _ first) (k.publication _ _ _ _ _ _ _ second)
  exact .inr ⟨d,e,⟨u,m,r⟩,v,⟨w,n,q⟩,z,⟨xs,ts,tr,ys⟩,
    ⟨first,tailL,lastL⟩,⟨second,tailR,lastR⟩⟩

end Discv5.Init.X86_64
