import ImportedProofs.Secp256k1Sign.WhoContextX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read)
open Discv5.Copy.X86_64

set_option maxRecDepth 38000
set_option maxHeartbeats 3000000
attribute [local irreducible] publicKey ephemeral DeriveKeys.reference IDSign.reference invokeSite

variable {s t u v x y : Cpu} {i k : Input} {j : Nat} {l : LinkLayout} {pt qt : Vector UInt8 33}
  {xs ys : List Observation}
variable {g f : Grants}

structure FirstID (g : Grants) (l : LinkLayout) (s : Cpu) (i : Input) (j : Nat)
    (v x : Cpu) (xs : List Observation) : Prop where
  call : PartyCall l s i j .initiator (invokeSite l .copyLocal v)
  entry : Entry g (invokeSite l .copyLocal v)
  ran : Completed (invokeSite l .copyLocal v) x xs
  next : Active s i j x
  pc : x.rip = s.rip + 131
  cursor : x.regs.rax = (localArea i).base + 32
  moved : Move i (byteView v.mem) (byteView x.mem) (localArea i) i.layout.sourceId.base

structure Parties (g : Grants) (l : LinkLayout) (s : Cpu) (i : Input) (j : Nat) (pt : Vector UInt8 33)
    (v x y : Cpu) (xs ys : List Observation) : Prop where
  first : FirstID g l s i j v x xs
  call : PartyCall l s i j .recipient (invokeSite l .copyRemote x)
  entry : Entry g (invokeSite l .copyRemote x)
  ran : Completed (invokeSite l .copyRemote x) y ys
  next : Active s i j y
  pc : y.rip = s.rip + 147
  moved : Move i (byteView x.mem) (byteView y.mem) (remoteArea i) (request i j)
  derive : DeriveCall l s i j (invokeSite l .derive y)
  bytes : Prepared i j pt (byteView (invokeSite l .derive y).mem)

structure IdentityStart (g : Grants) (l : LinkLayout) (s : Cpu) (i : Input) (j : Nat) (pt : Vector UInt8 33)
    (v : Cpu) : Prop where
  active : Active s i j v
  pc : v.rip = s.rip + 110
  valid : i.layout.Valid i.send
  matched : waiting i = some j
  inputs : Ready i j pt (byteView v.mem)
  consumed : Consumed i (byteView v.mem)
  clear : PushClear s i
  localIP : canonical (target l s.rip .copyLocal) = true
  remoteIP : canonical (target l s.rip .copyRemote) = true
  deriveIP : canonical (target l s.rip .derive) = true
  grant : Entry g (invokeSite l .copyLocal v)
  further : ∀ x xs, FirstID g l s i j v x xs → Entry g (invokeSite l .copyRemote x)

theorem IdentityStart.first (h : IdentityStart g l s i j pt v)
    (run : Completed (invokeSite l .copyLocal v) x xs) : FirstID g l s i j v x xs := by
  have a := loan h.valid h.matched
  obtain ⟨call,mem⟩ := h.active.local_id h.pc h.localIP h.clear
  obtain ⟨active,pc,cursor,move⟩ := call.leave a h.grant run
  exact ⟨call,h.grant,run,active,pc,cursor,Party.enter a .initiator move (fun p hp => by rw [byteView_read,byteView_read]; exact mem p hp)⟩

theorem IdentityStart.second (h : IdentityStart g l s i j pt v)
    (first : FirstID g l s i j v x xs)
    (run : Completed (invokeSite l .copyRemote x) y ys) : Parties g l s i j pt v x y xs ys := by
  have a := loan h.valid h.matched
  obtain ⟨call,mem⟩ := first.next.remote_id first.pc first.cursor h.remoteIP h.clear
  have entry := h.further x xs first
  obtain ⟨active,pc,_,move⟩ := call.leave a entry run
  have right := Party.enter (m := (byteView x.mem)) a .recipient move (fun p hp => by rw [byteView_read,byteView_read]; exact mem p hp)
  obtain ⟨derive,keep⟩ := active.derive pc h.deriveIP h.clear
  exact ⟨first,call,entry,run,active,pc,right,derive,
    h.inputs.prepared h.valid h.matched h.consumed first.moved right keep⟩

theorem IdentityStart.pair (a : IdentityStart g l s i j pt u) (b : IdentityStart f l t k j qt v)
    (pc : s.rip = t.rip) (sp : s.regs.rsp = t.regs.rsp) (pub : SearchPublic i k) :
    ∃ x y x' y' xs ys, Parties g l s i j pt u x y xs ys ∧ Parties f l t k j qt v x' y' xs ys ∧
      xs.length = 36 ∧ ys.length = 36 := by
  have la := (a.active.local_id a.pc a.localIP a.clear).1
  have lb := (b.active.local_id b.pc b.localIP b.clear).1
  obtain ⟨x,x',xs,ax,bx,_,_,firstBound⟩ := copy_pair a.grant b.grant (la.same lb pc sp pub)
  have left := a.first ax
  have right := b.first bx
  have ra := (left.next.remote_id left.pc left.cursor a.remoteIP a.clear).1
  have rb := (right.next.remote_id right.pc right.cursor b.remoteIP b.clear).1
  obtain ⟨y,y',ys,ay,by',_,_,secondBound⟩ := copy_pair (a.further _ _ left)
    (b.further _ _ right) (ra.same rb pc sp pub)
  rw [la.len] at firstBound
  rw [ra.len] at secondBound
  exact ⟨x,y,x',y',xs,ys,a.second left ay,b.second right by',firstBound,secondBound⟩

end Discv5.OnWhoareyou.X86_64
