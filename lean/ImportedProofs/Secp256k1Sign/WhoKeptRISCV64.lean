import ImportedProofs.Secp256k1Sign.WhoSimpleRISCV64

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

open Discv5.RecordChange.RISCV64 (StackSaved)
open Crypto.ARM64.Imported (caller_region_contains_offset)
variable {u : CPU} {pt : Vector UInt8 33} {c : PartySpace}
    {l : LinkLayout} {side : Party} {ev : List Copy.RISCV64.Access}

def savedAt (s : CPU) (q : Addr) := ∃ b < 104, q = frameSP s + BitVec.ofNat 64 b

structure Intact (s : CPU) (i : Input) (v : CPU) : Prop where
  valid : i.layout.Valid i.send
  queue : SameBytes i.mem v.mem i.layout.actions
  saved : ∀ q, savedAt s q → v.mem.read8 q = (RecordChange.RISCV64.openedState s).mem.read8 q

theorem Accepted.intact (h : Accepted r i j pt m t) : Intact r.initial i t := by
  refine ⟨h.valid,h.queue,?_⟩
  rintro _ ⟨b,hb,rfl⟩
  exact h.saved.frame b hb

theorem Intact.change (h : Intact s i t) (mem : u.mem = t.mem) : Intact s i u := by
  refine ⟨h.valid,?_,?_⟩
  · rw [mem]; exact h.queue
  · intro q hq
    rw [mem]
    exact h.saved q hq

structure PartyFrame (p : Placement) (c : PartySpace) (s : CPU) (i : Input) (side : Party) : Prop where
  visible : ∀ q, i.layout.actions.Contains q → c.seen q
  clean : ∀ q, savedAt s q ∨ i.layout.actions.Contains q ∨ (s.mem.perm q).x = true →
    ∀ x, (side.dst i).Contains x → p.physical q ≠ p.physical x

theorem IdentityRun.unchanged (h : IdentityRun p c l s i j side u m n ev)
    (grant : PartyFrame p c s i side) (q : Addr)
    (apart : savedAt s q ∨ i.layout.actions.Contains q ∨ (s.mem.perm q).x = true) :
    (afterID p c u n).mem.read8 q = u.mem.read8 q := by
  by_cases seen : c.seen q
  · obtain ⟨dst,_,len,_⟩ := h.start.call.args h.start.view.regs
    have moved := copy_effect h.start.grant h.ran (n := 32) (by rw [len]; rfl)
    rw [dst,← Party.width i side] at moved
    have valid := (Party.room h.start.loan side).1.1
    exact (h.projected.mapped.ram q seen).symm.trans
      ((moved.frame q (fun k hk => grant.clean q apart _
        (caller_region_contains_offset _ valid k hk))).trans (h.start.view.ram q seen))
  · simp only [afterID,projection,projectedCPU,projectedMemory,Arm64.Memory.read8,translation,seen,↓reduceIte]

theorem IdentityRun.intact (h : IdentityRun p c l s i j side u m n ev)
    (grant : PartyFrame p c s i side) (kept : Intact s i u) : Intact s i (afterID p c u n) := by
  refine ⟨kept.valid,kept.queue.trans ⟨kept.valid.actions.1,?_⟩,?_⟩
  · exact fun q hit => h.unchanged grant q (.inr (.inl hit))
  · exact fun q hit => (h.unchanged grant q (.inl hit)).trans (kept.saved q hit)

theorem IdentityRun.resume (h : IdentityRun p c r.link r.initial i j side u m n ev)
    (grant : PartyFrame p c r.initial i side) (start : Running r m u)
    (maps : translation p c.seen c.owned = layout) (ram : p.ordinary = ordinary) :
    Running r n (afterID p c u n) := by
  have projected := h.projected
  have keep := h.unchanged grant
  unfold afterID at keep ⊢
  rw [maps,ram] at projected
  rw [maps] at keep ⊢
  apply start.resume projected
  intro q exec
  rw [← start.permission] at exec
  exact keep q (.inr (.inr exec))

end Discv5.OnWhoareyou.RISCV64
