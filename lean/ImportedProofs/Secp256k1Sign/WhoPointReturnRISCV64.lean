import ImportedProofs.Secp256k1Sign.WhoPointEntryRISCV64
import ImportedProofs.Secp256k1Sign.InitNativeEffectsRISCV64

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

variable {base policy} {c : CallIn base policy} {e : Environment c}
    {out : CPU × RegisterMachine} {trace : List (List Access)}

structure PointSpace (r : Runtime layout ordinary) (c : CallIn base policy) : Prop where
  map : c.layout = layout
  ram : c.ordinary = ordinary
  away : ∀ q, (r.initial.mem.perm q).x = true ∨ r.reads q →
    ¬ (fullStack c.cpu).Contains q ∧ ¬ (outputArea c.cpu).Contains q

theorem Running.resume_point (h : Running r c.machine c.cpu) (space : PointSpace r c)
    (run : Return c e (keyContext i) out trace) : Running r out.2 out.1 := by
  obtain ⟨_,path⟩ := run.ran.retirements
  have post := run.post
  have kept : ∀ q, (r.initial.mem.perm q).x = true ∨ r.reads q →
      out.1.mem.cells q = c.cpu.mem.cells q := fun q hit =>
    post.frame q (space.away q hit).1 (space.away q hit).2
  refine ⟨h.loaded.retained post.permissions ?_,space.map ▸ post.state,h.system.trans post.system,
    fun q => (h.permission q).trans (post.permissions q),?_,
    h.ram.trans (space.ram ▸ post.metadata),h.effects.trans (Init.RISCV64.scalar_effects path),
    (post.globals 3 (.inl rfl)).trans h.gp,(post.globals 4 (.inr rfl)).trans h.tp⟩
  · intro q pos
    have exec := h.loaded.executable _ pos
    rw [← h.permission] at exec
    exact Crypto.ARM64.Imported.read8_of_cell _ (kept _ (.inl exec))
  · intro q read old
    have previous := h.eager q read old
    simpa only [Arm64.Memory.isLazyFree,kept q (.inr read)] using previous

structure PointGrant (r : Runtime layout ordinary) (i : Input) (n v w : RegisterMachine)
    (c : CallIn (target r.link r.initial.pc .publicKey) policy) : Prop where
  cpu : c.cpu = atPoint r i n v
  machine : c.machine = w
  stack : SendMessage.Within (fullStack c.cpu) i.layout.stack
  space : PointSpace r c

noncomputable def afterKeyTest (r : Runtime layout ordinary) (i : Input) (t : CPU) :=
  {t with pc := r.initial.pc + if (publicKey (ephemeral i)).isSome then 110 else 510}

structure Checked (r : Runtime layout ordinary) (i : Input) (j : Nat)
    (out : CPU × RegisterMachine) (last : RegisterMachine) : Prop where
  ret : Running r out.2 out.1
  ip : out.1.pc = r.initial.pc + 106
  active : Active r.initial i j out.1
  selected : Selected i j out.1.mem (out.1.reg 10)
  actions : SameBytes i.mem out.1.mem i.layout.actions
  tested : r.localRun 37 out.2 out.1 .key last
  running : Running r last (afterKeyTest r i out.1)

theorem ReadyKey.check {c : CallIn (target r.link r.initial.pc .publicKey) policy}
    {env : Environment c} (h : ReadyKey r p a link i j m n z y v w xs tr)
    (grant : PointGrant r i n v w c) (run : Return c env (keyContext i) out trace) :
    ∃ last, Checked r i j out last := by
  have start : Running r c.machine c.cpu := by rw [grant.cpu,grant.machine]; exact h.running
  have returned := start.resume_point grant.space run
  have pc := run.ran.returned.trans ((congrArg (fun q : CPU => q.reg 1) grant.cpu).trans h.draw.call.back)
  obtain ⟨last,step,done⟩ := returned.block 37 .key pc
    (by intro b hb; exact False.elim (List.not_mem_nil hb))
  obtain ⟨test,active,ok⟩ := h.draw.selected grant.cpu grant.stack run
  have same := (h.before.start h.rights).2.trans (h.draw.actions grant.cpu grant.stack run h.rights.visible)
  change Running r last (keyTest.step out.1) at done
  rw [test] at done
  exact ⟨last,returned,pc,active,ok,same,step,done⟩

end Discv5.OnWhoareyou.RISCV64
