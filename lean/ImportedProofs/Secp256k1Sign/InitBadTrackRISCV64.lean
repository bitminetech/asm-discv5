import ImportedProofs.Secp256k1Sign.InitBadSlotsRISCV64

namespace Discv5.Init.RISCV64.Example

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RISCV64.UserRAM
open Discv5.Reseed.RISCV64 (VirtualState PeerPlatform)
open Crypto.Secp256k1.PublicKey.RISCV64 (Image imagesAt codeRegion)
open RecordBuild.Change (window)

set_option maxRecDepth 58000
set_option maxHeartbeats 5200000

open Discv5.Reseed.RISCV64 (SamePermission projected_permissions projectedMemory)
variable {s t : CPU} {m n : RegisterMachine} {e : Edge} {r : Block} {xs : History} {ys : Callees}

def ReadyPC (pc : Addr) :=
  pc = 2097152 ∨ pc = 2097202 ∨ pc = 2097206 ∨ pc = 2097212 ∨
  pc = 2097216 ∨ pc = 2097462 ∨ pc = 3145728

structure Track (s : CPU) : Prop where
  perm : SamePermission cpu s
  slots : Slots s.mem
  pc : ReadyPC s.pc
  stage : s.pc = 2097202 → s = startCPU cpu
  zero : s.pc = 2097206 →
    ∃ (g : ZeroLoan plan .stage (startCPU cpu)), ∃ tr, ZeroRun g 2096 s tr
  key : s.pc = 2097212 → Mounted (invoke plan.link args .publicKey s)

theorem track_initial : Track cpu :=
  ⟨fun _ => rfl,slots,.inl rfl,fun h => False.elim ((by decide : (2097152 : Addr) ≠ 2097202) h),
    fun h => False.elim ((by decide : (2097152 : Addr) ≠ 2097206) h),
    fun h => False.elim ((by decide : (2097152 : Addr) ≠ 2097212) h)⟩

theorem track_open : Track (startCPU cpu) := by
  have pc : (startCPU cpu).pc = 2097202 := launch.stage.sitePC.pc
  refine ⟨opened,saved,.inr (.inl pc),fun _ => rfl,?_,?_⟩ <;> rw [pc] <;> intro h <;> contradiction

theorem track_zero {g : ZeroLoan plan .stage (startCPU cpu)} {tr}
    (run : ZeroRun g 2096 s tr) : Track s := by
  have pc : s.pc = 2097206 := (ZeroRun.resume run launch.stage.sitePC).pc
  refine ⟨?_,?_,.inr (.inr (.inl pc)),?_,fun _ => ⟨_,_,run⟩,?_⟩
  · obtain ⟨_,_,proj,rfl⟩ := run
    intro q
    have keep := proj.same q
    rw [invoke_memory] at keep
    exact (opened q).trans keep
  · obtain ⟨last,_,_,rfl⟩ := run
    intro q h
    change (projectedMemory plan.layout last atZero.mem).rawPerm q = _
    rw [projected_permissions,atZero,invoke_memory]
    exact saved q h
  all_goals rw [pc]; intro h; contradiction

theorem Track.key_args (h : Track s) (pos : After args .stage s) : Track (atKey s) := by
  obtain ⟨g,tr,run⟩ := h.zero pos.pc
  obtain ⟨site,mem,_⟩ := pos.key_call
  have pc : (atKey s).pc = 2097212 := site.pc
  have eq : (atKey s).mem = s.mem := mem
  refine ⟨?_,eq.symm ▸ h.slots,.inr (.inr (.inr (.inl pc))),?_,?_,fun _ => mounted run⟩
  · intro q; rw [eq]; exact h.perm q
  all_goals rw [pc]; intro bad; contradiction

theorem track_end (perm : SamePermission cpu s) (data : Slots s.mem)
    (loc : s.pc = 2097216 ∨ s.pc = 2097462 ∨ s.pc = 3145728) : Track s := by
  refine ⟨perm,data,.inr (.inr (.inr (.inr loc))),?_,?_,?_⟩
  all_goals rcases loc with h|h|h <;> rw [h] <;> intro bad <;> contradiction

theorem Track.tail (h : Track s) (mem : t.mem = s.mem)
    (pc : t.pc = 2097462 ∨ t.pc = 3145728) : Track t := by
  apply track_end _ _ (.inr pc)
  · intro q; rw [mem]; exact h.perm q
  · rw [mem]; exact h.slots

theorem Track.edge (h : Track s) (pos : At args s (site e)) : e = .stage ∨ e = .publicKey := by
  have pc := h.pc
  rw [pos.pc] at pc
  unfold ReadyPC at pc
  revert pc
  cases e <;> decide +kernel

end Discv5.Init.RISCV64.Example
