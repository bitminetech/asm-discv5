import ImportedProofs.Secp256k1Sign.WhoContextARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64
open Discv5.Copy.ARM64

set_option maxRecDepth 38000
set_option maxHeartbeats 3000000
attribute [local irreducible] publicKey ephemeral DeriveKeys.reference IDSign.reference invokeSite

variable {s t u v x y : State} {i k : Input} {j : Nat} {l : LinkLayout} {pt qt : Vector UInt8 33}
  {xs ys : List Observation}


structure FirstID (l : LinkLayout) (s : State) (i : Input) (j : Nat)
    (v x : State) (xs : List Observation) : Prop where
  call : PartyCall l s i j .initiator (invokeSite l .copyLocal v)
  entry : Entry (invokeSite l .copyLocal v)
  ran : Completed (invokeSite l .copyLocal v) x xs
  next : Active s i j x
  pc : x.pc = s.pc + 132
  cursor : destination x = (localArea i).base + 32
  moved : Move i v.mem x.mem (localArea i) i.layout.sourceId.base

structure Parties (l : LinkLayout) (s : State) (i : Input) (j : Nat) (pt : Vector UInt8 33)
    (v x y : State) (xs ys : List Observation) : Prop where
  first : FirstID l s i j v x xs
  call : PartyCall l s i j .recipient (invokeSite l .copyRemote x)
  entry : Entry (invokeSite l .copyRemote x)
  ran : Completed (invokeSite l .copyRemote x) y ys
  next : Active s i j y
  pc : y.pc = s.pc + 144
  moved : Move i x.mem y.mem (remoteArea i) (request i j)
  derive : DeriveCall l s i j (invokeSite l .derive y)
  bytes : Prepared i j pt (invokeSite l .derive y).mem

structure IdentityStart (l : LinkLayout) (s : State) (i : Input) (j : Nat) (pt : Vector UInt8 33)
    (v : State) : Prop where
  active : Active s i j v
  pc : v.pc = s.pc + 112
  valid : i.layout.Valid i.send
  matched : waiting i = some j
  inputs : Ready i j pt v.mem
  consumed : Consumed i v.mem
  grant : Entry (invokeSite l .copyLocal v)
  further : ∀ x xs, FirstID l s i j v x xs → Entry (invokeSite l .copyRemote x)

theorem IdentityStart.first (h : IdentityStart l s i j pt v)
    (run : Completed (invokeSite l .copyLocal v) x xs) : FirstID l s i j v x xs := by
  have a := loan h.valid h.matched
  obtain ⟨call,mem⟩ := h.active.local_id h.pc l
  obtain ⟨active,pc,cursor,move⟩ := call.leave a h.grant run
  exact ⟨call,h.grant,run,active,pc,cursor,Party.enter a .initiator move (fun p _ => by rw [mem])⟩

theorem IdentityStart.second (h : IdentityStart l s i j pt v)
    (first : FirstID l s i j v x xs)
    (run : Completed (invokeSite l .copyRemote x) y ys) : Parties l s i j pt v x y xs ys := by
  have a := loan h.valid h.matched
  obtain ⟨call,mem⟩ := first.next.remote_id first.pc first.cursor l
  have entry := h.further x xs first
  obtain ⟨active,pc,_,move⟩ := call.leave a entry run
  have right := Party.enter (m := x.mem) a .recipient move (fun p _ => by rw [mem])
  obtain ⟨derive,keep⟩ := active.derive pc l
  exact ⟨first,call,entry,run,active,pc,right,derive,
    h.inputs.prepared h.valid h.matched h.consumed first.moved right (fun p _ => by rw [keep])⟩

theorem IdentityStart.pair (a : IdentityStart l s i j pt u) (b : IdentityStart l t k j qt v)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (pub : SearchPublic i k) :
    ∃ x y x' y' xs ys, Parties l s i j pt u x y xs ys ∧ Parties l t k j qt v x' y' xs ys ∧
      xs.length ≤ 164 ∧ ys.length ≤ 164 := by
  have la := (a.active.local_id a.pc l).1
  have lb := (b.active.local_id b.pc l).1
  obtain ⟨x,x',xs,ax,bx,_,_,firstBound⟩ := copy_pair a.grant b.grant (la.same lb pc sp pub)
  have left := a.first ax
  have right := b.first bx
  have ra := (left.next.remote_id left.pc left.cursor l).1
  have rb := (right.next.remote_id right.pc right.cursor l).1
  obtain ⟨y,y',ys,ay,by',_,_,secondBound⟩ := copy_pair (a.further _ _ left)
    (b.further _ _ right) (ra.same rb pc sp pub)
  rw [la.len] at firstBound
  rw [ra.len] at secondBound
  exact ⟨x,y,x',y',xs,ys,a.second left ay,b.second right by',firstBound,secondBound⟩

end Discv5.OnWhoareyou.ARM64
