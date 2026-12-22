import ImportedProofs.Secp256k1Sign.WhoSelected
import ImportedProofs.Secp256k1Sign.WhoIdentityRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Init.RISCV64.KeyCall (CallIn Environment Return fullStack)
open Discv5.PacketEncode.RISCV64 (translation ramView)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.Reseed.RISCV64 (VirtualState)
open Discv5.SendMessage (Within)
open Crypto.ARM64.Imported (caller_region_contains_offset)

set_option maxHeartbeats 2300000
set_option maxRecDepth 32000
attribute [local irreducible] keyContext publicKey ephemeral

variable {s t u v x y : CPU} {l : LinkLayout} {i k : Input} {j : Nat}
  {p q : Placement} {link : Hash.RISCV64.LinkedImage} {a b : DrawSpace}
  {m n r z : RegisterMachine} {xs : List Access}

def publicEntry (l : LinkLayout) (s x : CPU) :=
  entryState l .publicKey s.pc (publicArgs.foldl (fun q op => op.step q) x)

structure ScalarStart (p : Placement) (a : DrawSpace) (link : Hash.RISCV64.LinkedImage)
    (l : LinkLayout) (s : CPU) (i : Input) (j : Nat) (u : CPU) (m : RegisterMachine) : Prop where
  site : DrawKey l s i j u
  valid : i.layout.Valid i.send
  input : i.Valid
  w : waiting i = some j
  data : ∀ p', held i p' → (ramView p m).read8 p' = i.mem.read8 p'
  grant : DrawGrant p a link i u m

structure Drawn (p : Placement) (a : DrawSpace) (link : Hash.RISCV64.LinkedImage)
    (l : LinkLayout) (s : CPU) (i : Input) (j : Nat) (u : CPU) (m n : RegisterMachine)
    (xs : List Access) (x : CPU) : Prop where
  start : ScalarStart p a link l s i j u m
  draw : Drew p a link i u m n xs
  effect : Random.RISCV64.WrapperEffect link u x
  view : VirtualState (translation p a.seen a.owned) n x
  next : Active s i j x
  pc : x.pc = s.pc + 82
  call : PointCall l s i j (publicEntry l s x)
  same : ∀ q, held i q → (publicEntry l s x).mem.read8 q = (ramView p n).read8 q

theorem ScalarStart.drawn (h : ScalarStart p a link l s i j u m)
    (draw : Drew p a link i u m n xs) : ∃ x, Drawn p a link l s i j u m n xs x := by
  obtain ⟨x,effect,view⟩ := draw.1.out
  obtain ⟨active,pc⟩ := h.site.after h.grant.entry.entry.view.regs view.regs draw.2.2.2.2.1
  obtain ⟨_,call,mem⟩ := active.point pc l
  refine ⟨x,h,draw,effect,view,active,pc,call,?_⟩
  intro q seen
  exact (congrArg (fun m : Memory => m.read8 q) mem).trans (view.ram q (h.grant.visible q seen)).symm

theorem ScalarStart.pair (left : ScalarStart p a link l s i j u m)
    (right : ScalarStart q b link l t k j v r)
    (pc : s.pc = t.pc) (sp : frameSP s = frameSP t) (pub : ControlPublic i k) :
    ∃ n z xs x y, Drawn p a link l s i j u m n xs x ∧ Drawn q b link l t k j v r z xs y ∧
      Random.RISCV64.ticks link u = Random.RISCV64.ticks link v := by
  obtain ⟨n,z,tr,one,two,cost⟩ := left.site.pair right.site pub.toSearchPublic pc sp left.valid right.valid
    left.input right.input left.data right.data left.grant right.grant
  obtain ⟨x,lft⟩ := left.drawn one
  obtain ⟨y,rgt⟩ := right.drawn two
  exact ⟨n,z,tr,x,y,lft,rgt,cost⟩

variable {base policy} {c : CallIn base policy}

theorem Drawn.input (h : Drawn p a link l s i j u m n xs x) (cpu : c.cpu = publicEntry l s x) :
    Init.RISCV64.KeyCall.Input c (keyContext i) := by
  have scalar := (loan h.start.valid h.start.w).scalar
  apply h.draw.2.2.1.to_key
  intro k hk
  rw [cpu,h.call.secret]
  exact h.same _ (.inr (scalar.2 _ (caller_region_contains_offset _ scalar.1 k hk)))

theorem Drawn.pair {other} {d : CallIn base other}
    (left : Drawn p a link l s i j u m n xs x) (right : Drawn q b link l t k j v r z xs y)
    (one : c.cpu = publicEntry l s x) (two : d.cpu = publicEntry l t y)
    (pc : s.pc = t.pc) (sp : frameSP s = frameSP t) (pub : ControlPublic i k)
    (e : Environment c) (f : Environment d) :
    ∃ tr w w', Return c e (keyContext i) w tr ∧ Return d f (keyContext k) w' tr := by
  apply key_pair (left.input one) (right.input two) _ pub left.start.w e f
  rw [one,two]
  exact left.call.together right.call pub.toSearchPublic pc sp

theorem Drawn.selected {c : CallIn (target l s.pc .publicKey) policy} {env out tr}
    (h : Drawn p a link l s i j u m n xs x) (cpu : c.cpu = publicEntry l s x)
    (stack : Within (fullStack c.cpu) i.layout.stack) (run : Return c env (keyContext i) out tr) :
    keyTest.step out.1 = {out.1 with pc := s.pc + if (publicKey (ephemeral i)).isSome then 110 else 510} ∧
    Active s i j out.1 ∧ Selected i j out.1.mem (out.1.reg 10) := by
  have call : PointCall l s i j c.cpu := by rw [cpu]; exact h.call
  obtain ⟨test,active,result⟩ := call.generated run h.start.valid stack
  refine ⟨test,active,Selected.of_draw result h.start.valid h.start.input h.start.w
    h.start.grant.stack h.start.data h.draw.2.2.1 ?_⟩
  rw [cpu]
  exact h.same

end Discv5.OnWhoareyou.RISCV64
