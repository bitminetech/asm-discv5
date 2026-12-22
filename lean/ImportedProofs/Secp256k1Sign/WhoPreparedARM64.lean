import ImportedProofs.Secp256k1Sign.WhoKeptARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64
open Discv5.Copy.ARM64

set_option maxRecDepth 38000
set_option maxHeartbeats 3000000
attribute [local irreducible] publicKey ephemeral DeriveKeys.reference IDSign.reference invokeSite

variable {s t u v x y : State} {i k : Input} {j : Nat} {l : LinkLayout} {pt qt : Vector UInt8 33}
  {xs ys : List Observation}



def identityEvents (l : LinkLayout) (v x y : State) :=
  invokeEvents l .copyLocal v ++ invokeEvents l .copyRemote x ++ invokeEvents l .derive y

structure AtDerive (l : LinkLayout) (s : State) (i : Input) (j : Nat)
    (pt : Vector UInt8 33) (v x y : State) (xs ys : List Observation) : Prop where
  accepted : Accepted l s i j pt v
  start : IdentityStart l s i j pt v
  copies : Parties l s i j pt v x y xs ys
  kept : Intact s i (invokeSite l .derive y)

theorem AtDerive.same {X Y : State}
    (a : AtDerive l s i j pt v x y xs ys) (b : AtDerive l t k j qt u X Y xs ys)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    identityEvents l v x y = identityEvents l u X Y := by
  have x0 := a.copies.first
  have y0 := b.copies.first
  have one := (plain_copy_local l).events pc sp a.start.pc b.start.pc
    a.start.active.stack b.start.active.stack
  have two := (plain_copy_remote l).events pc sp x0.pc y0.pc
    x0.next.stack y0.next.stack
  have three := (plain_derive l).events pc sp a.copies.pc b.copies.pc
    a.copies.next.stack b.copies.next.stack
  rw [identityEvents,identityEvents,one,two,three]

theorem Accepted.pair (a : Accepted l s i j pt v) (b : Accepted l t k j qt u)
    (left : IdentityAccess l s i j v) (right : IdentityAccess l t k j u)
    (keep : Intact s i v) (keep' : Intact t k u)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (pub : SearchPublic i k) :
    ∃ x y X Y xs ys, AtDerive l s i j pt v x y xs ys ∧ AtDerive l t k j qt u X Y xs ys ∧
      xs.length ≤ 164 ∧ ys.length ≤ 164 ∧ identityEvents l v x y = identityEvents l u X Y := by
  have start := a.start left
  have next := b.start right
  obtain ⟨x,y,X,Y,xs,ys,one,two,lo,hi⟩ := start.pair next pc sp pub
  have c : AtDerive l s i j pt v x y xs ys := ⟨a,start,one,one.intact start keep⟩
  have d : AtDerive l t k j qt u X Y xs ys := ⟨b,next,two,two.intact next keep'⟩
  exact ⟨x,y,X,Y,xs,ys,c,d,lo,hi,c.same d pc sp⟩

end Discv5.OnWhoareyou.ARM64
