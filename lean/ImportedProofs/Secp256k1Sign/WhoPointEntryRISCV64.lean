import ImportedProofs.Secp256k1Sign.WhoRandomReturnRISCV64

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

noncomputable def afterDraw (r : Runtime layout ordinary) (i : Input) (n v : RegisterMachine) :=
  projection layout v (scalarEntry r i n)

noncomputable def atPoint (r : Runtime layout ordinary) (i : Input) (n v : RegisterMachine) :=
  publicEntry r.link r.initial (afterDraw r i n v)

structure ReadyKey (r : Runtime layout ordinary) (p : Placement) (a : DrawSpace)
    (link : Hash.RISCV64.LinkedImage) (i : Input) (j : Nat)
    (m n z y v w : RegisterMachine) (xs : List RequestFind.RISCV64.Access)
    (tr : List Access) : Prop where
  before : AtRandom r p i j m n z y xs
  rights : KeyGrants p a link r.link r.initial i j (scalarEntry r i n) y
  draw : Drawn p a link r.link r.initial i j (scalarEntry r i n) y v tr (afterDraw r i n v)
  view : Running r v (afterDraw r i n v)
  path : ∃ q, r.localRun 30 v (afterDraw r i n v) .publicKey q ∧ r.callRun 36 q .publicKey w
  running : Running r w (atPoint r i n v)

theorem AtRandom.ready (h : AtRandom r p i j m n z y xs)
    (rights : KeyGrants p a link r.link r.initial i j (scalarEntry r i n) y)
    (space : RandomSpace r a) (g : DrawMapping layout p a)
    (draw : Drawn p a link r.link r.initial i j (scalarEntry r i n) y v tr t) :
    ∃ w, ReadyKey r p a link i j m n z y v w xs tr := by
  have entry := h.running
  have fresh := draw.rebase g entry.mapped
  have view := entry.resume_random space rights.grant.entry draw.draw.1 draw.draw.2.1
    draw.draw.2.2.2.2.2.1 draw.draw.2.2.2.2.2.2
  obtain ⟨q,run,args⟩ := view.block 30 .publicKey fresh.pc
    (by intro b hb; exact False.elim (List.not_mem_nil hb))
  obtain ⟨w,call,point⟩ := args.call 36 .publicKey (fresh.next.point fresh.pc r.link).1
  exact ⟨w,h,rights,fresh,view,⟨q,run,call⟩,point⟩

noncomputable def pointEvents (r : Runtime layout ordinary) (i : Input) (n v : RegisterMachine) :=
  drawEvents r i n ++ [wrapperObservations (afterDraw r i n v) (block r.link (.args .publicKey)),
    fetches r.link .publicKey r.initial.pc]

theorem ReadyKey.same {other : TranslatedMemory} {memory} {d : Runtime other memory}
    {q b m' n' z' y' v' w'} (x : ReadyKey r p a link i j m n z y v w xs tr)
    (b' : ReadyKey d q b link k j m' n' z' y' v' w' xs tr)
    (same : Common r d) (pub : SearchPublic i k) :
    pointEvents r i n v = pointEvents d k n' v' := by
  have pc := x.draw.pc.trans ((congrArg (· + 82) same.pc).trans b'.draw.pc.symm)
  have eq := Segment.public .publicKey d.link pc trivial
  simp only [Segment.part] at eq
  rw [pointEvents,pointEvents,x.before.same b'.before same pub,same.link,eq,same.pc]

end Discv5.OnWhoareyou.RISCV64
