import ImportedProofs.Secp256k1Sign.WhoPointReturnRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState SamePermission)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.RecordChange.RISCV64 (projection)
open Discv5.RecordBuild.RISCV64 (wrapperObservations)

set_option maxRecDepth 54000
set_option maxHeartbeats 4400000

variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {r : Runtime layout ordinary}
    {p : Placement} {m n z : RegisterMachine} {s t : CPU} {i k : Input}
    {xs : List RequestFind.RISCV64.Access}


open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.RecordChange.RISCV64 (Projected)
open Discv5.Reseed.RISCV64 (NativeEffects projectedCPU projectedMemory projected_permissions_rwx
    projected_read projected_reg)
open Discv5.Random.RISCV64 (ExactRun Boundary ticks run_wrapper_fixed)
open Discv5.SendMessage.RISCV64 (Scheduled scheduled_steps)
open Discv5.PacketEncode.RISCV64 (translation)

open Discv5.Init.RISCV64.KeyCall (CallIn Environment Return fullStack outputArea)
open Discv5.PacketEncode (SameBytes)

variable {j : Nat} {a : DrawSpace} {link : Hash.RISCV64.LinkedImage} {tr : List Access}
    {y v w : RegisterMachine}
attribute [local irreducible] keyContext publicKey ephemeral

variable {other : TranslatedMemory} {memory : Addr → Prop} {d : Runtime other memory}
    {q : Placement} {b : DrawSpace} {m' n' z' y' v' w' : RegisterMachine}

structure PointPort (r : Runtime layout ordinary) (i : Input) (n v w : RegisterMachine) where
  policy : CPU → Crypto.Baseline.BorrowScope
  call : CallIn (target r.link r.initial.pc .publicKey) policy
  rights : PointGrant r i n v w call
  env : Environment call

structure AnswerEntry (r : Runtime layout ordinary) (p : Placement) (a : DrawSpace)
    (link : Hash.RISCV64.LinkedImage) (i : Input) (j : Nat) : Prop where
  opening : SearchEntry r p i
  wait : waiting i = some j
  pointer : PointerAccess r i
  space : RandomSpace r a
  mapping : DrawMapping layout p a
  access : ∀ {m n z y xs}, AtRandom r p i j m n z y xs →
    KeyGrants p a link r.link r.initial i j (scalarEntry r i n) y
  point : ∀ {m n z y v w xs tr}, ReadyKey r p a link i j m n z y v w xs tr →
    Nonempty (PointPort r i n v w)

theorem AnswerEntry.draw_pair (left : AnswerEntry r p a link i j) (right : AnswerEntry d q b link k j)
    (same : Common r d) (pub : ControlPublic i k) :
    ∃ m n z y v w m' n' z' y' v' w' xs tr,
      ReadyKey r p a link i j m n z y v w xs tr ∧ ReadyKey d q b link k j m' n' z' y' v' w' xs tr ∧
      xs.length ≤ 3941 ∧ ticks link (scalarEntry r i n) = ticks link (scalarEntry d k n') := by
  obtain ⟨m,n,z,m',n',z',xs,x,y,h⟩ := left.opening.pair right.opening same pub.toSearchPublic
  obtain ⟨first,one⟩ := x.random left.wait left.pointer
  obtain ⟨second,two⟩ := y.random right.wait right.pointer
  have lft := (one.start (left.access one)).1
  have rgt := (two.start (right.access two)).1
  rw [← same.link] at rgt
  have sp : frameSP r.initial = frameSP d.initial := by rw [frameSP,frameSP,same.stack]
  obtain ⟨v,v',tr,t,t',c,e,cost⟩ := lft.pair rgt same.pc sp pub
  rw [same.link] at e
  obtain ⟨w,a1⟩ := one.ready (left.access one) left.space left.mapping c
  obtain ⟨w',a2⟩ := two.ready (right.access two) right.space right.mapping e
  exact ⟨m,n,z,first,v,w,m',n',z',second,v',w',xs,tr,a1,a2,h,cost⟩

private theorem across {base base' policy policy'} {c : CallIn base policy}
    {c' : CallIn base' policy'} (eq : base = base')
    (one : Init.RISCV64.KeyCall.Input c (keyContext i))
    (two : Init.RISCV64.KeyCall.Input c' (keyContext k))
    (cpu : Init.RISCV64.KeyCall.PublicEntry c.cpu c'.cpu)
    (pub : ControlPublic i k) (wait : waiting i = some j)
    (e : Environment c) (f : Environment c') :
    ∃ ev x y, Return c e (keyContext i) x ev ∧ Return c' f (keyContext k) y ev := by
  subst base'
  exact key_pair one two cpu pub wait e f

theorem ReadyKey.pair (left : ReadyKey r p a link i j m n z y v w xs tr)
    (right : ReadyKey d q b link k j m' n' z' y' v' w' xs tr)
    (same : Common r d) (pub : ControlPublic i k) (c : PointPort r i n v w) (f : PointPort d k n' v' w') :
    ∃ ev x y, Return c.call c.env (keyContext i) x ev ∧ Return f.call f.env (keyContext k) y ev := by
  refine across (by rw [same.link,same.pc]) (left.draw.input c.rights.cpu) (right.draw.input f.rights.cpu)
    ?_ pub left.before.wait c.env f.env
  rw [c.rights.cpu,f.rights.cpu]
  have a1 := left.draw.call
  have a2 := right.draw.call
  have sp : frameSP r.initial = frameSP d.initial := by rw [frameSP,frameSP,same.stack]
  exact ⟨a1.stack.trans (sp.trans a2.stack.symm),
    a1.secret.trans ((congrArg (· + 13096) pub.context).trans a2.secret.symm),
    a1.output.trans ((congrArg (· + 13128) pub.context).trans a2.output.symm),
    a1.back.trans ((congrArg (· + 106) same.pc).trans a2.back.symm)⟩

end Discv5.OnWhoareyou.RISCV64
