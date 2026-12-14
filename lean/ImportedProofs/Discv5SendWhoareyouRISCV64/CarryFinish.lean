import ImportedProofs.Discv5SendWhoareyouRISCV64.CarryStages

namespace Discv5.SendWhoareyou.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.SendPacket.RISCV64
open Discv5.Action.RISCV64 (bufferLoan capacity used available)
open Discv5.RISCV64.LinuxRAM

set_option maxRecDepth 16000
set_option maxHeartbeats 950000

open Discv5.Baseline (Region)
open Discv5.Action.RISCV64 (buffer argScratch)
open Discv5.Bucket.RISCV64 (stackPointer savedGpr)
open Discv5.LogDistance.RISCV64 (link)

open Crypto.ARM64.Imported (read8_write64_outside_ne read8_of_cell)
open Crypto.Keccak256 (byteLength)

attribute [local irreducible] Arm64.Memory.write64 Arm64.Memory.read64 Fragment.run

variable {s t : CPU} {layout : TranslatedMemory} {binary : Binary} {base : Addr}
    {actual : Nat} {p : Placement}

theorem carry_read (rights : SamePermission s t) (a : Addr) (n : Nat)
    (clean : ∀ i < n, s.mem.isLazyFree (a + BitVec.ofNat 64 i) = false →
      t.mem.isLazyFree (a + BitVec.ofNat 64 i) = false)
    (read : s.mem.canRead a n = true) : t.mem.canRead a n = true := by
  have perms (b : Addr) (k : Nat) : t.mem.allPerm (·.r) b k = s.mem.allPerm (·.r) b k := by
    induction k generalizing b with
    | zero => rfl
    | succ k ih => simp only [Arm64.Memory.allPerm, rights b, ih]
  simp only [Arm64.Memory.canRead, Bool.and_eq_true, perms] at read ⊢
  refine ⟨read.1, ?_⟩
  have eager := read.2
  clear read
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [Arm64.Memory.allNoLazyFree, Bool.and_eq_true, Bool.not_eq_true'] at eager ⊢
    have first := clean 0 (by omega)
    simp at first
    refine ⟨first eager.1, ih _ ?_ eager.2⟩
    intro i hi
    rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
    exact clean _ (by omega)

theorem carry_write (rights : SamePermission s t) (a : Addr) (n : Nat) :
    t.mem.canWrite a n = s.mem.canWrite a n := by
  unfold Arm64.Memory.canWrite
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [Arm64.Memory.allPerm, rights a, ih]

theorem QueueSpace.validStack (space : QueueSpace binary base s layout p actual) :
    (privateStack s).Valid := by
  have lower := space.lower
  change (s.reg 2#5 - 1600#64).toNat + 1600 ≤ 2^64
  rw [BitVec.toNat_sub, show (1600#64).toNat = 1600 from rfl]
  omega

theorem Carried.original (pre : Carried s t layout) (stack : (privateStack s).Valid)
    {a : Addr} (obs : layout.observed a) (outside : ¬(privateStack s).Contains a)
    (away : UnchangedByLists s a) : t.mem.read8 a = s.mem.read8 a := by
  have low := slice_within stack (offset := 0) (bytes := 1488) (by change _ ≤ 1600; decide) (by decide)
  have frame := callerFrame_inside stack
  exact (pre.bytes a obs (fun h => outside (low.2 _ h)) away).trans
    (save_outside frame.1 (fun h => outside (frame.2 _ h)))

theorem Carried.spills (pre : Carried s t layout)
    (space : QueueSpace binary base s layout p actual) (rights : SamePermission s t)
    (read : ∀ u ∈ saveLocations,
      s.mem.canRead (s.reg 2#5 - 112#64 + BitVec.ofNat 64 u.2) 8 = true) :
    SpillState s t := by
  have stack := space.validStack
  refine ⟨pre.sp, ?_, ?_⟩
  · intro u hu
    refine Eq.trans (read64_of_bytes _ _ (savedMemory s) ?_) ?_
    · intro i
      have frame := spill_inside space.lower pre.sp u hu i.val i.isLt
      have inside := (callerFrame_inside stack).2 _ frame
      exact pre.bytes _ (space.seeStack _ inside) (frame_lower_disjoint stack _ frame)
        (.inl (space.stackCtx _ inside))
    · rw [pre.sp]
      exact save_at_slot s u hu
  · intro u hu
    exact carry_read rights _ _ (fun i hi => pre.eager _ (spill_inside space.lower pre.sp u hu i hi))
      (by rw [pre.sp]; exact read u hu)

theorem Carried.ready (pre : Carried s t layout)
    (space : QueueSpace binary base s layout p actual) (rights : SamePermission s t)
    (read : ∀ u ∈ saveLocations,
      s.mem.canRead (s.reg 2#5 - 112#64 + BitVec.ofNat 64 u.2) 8 = true)
    (textCtx : ∀ a, TextLoan (Callee.sendPacket.target binary base) a → ¬(scratch s).Contains a)
    (image : CallerText binary base s t)
    (pc : t.pc = base + BitVec.ofNat 64 Callee.sendPacket.site) :
    ReadyTail binary base s t actual := by
  refine ⟨image, pc, fun a hit => pre.original space.validStack (space.seeCode a hit)
    (space.code a hit).1 (.inl (textCtx a hit)), ?_, pre.spills space rights read⟩
  intro a hit
  apply pre.original space.validStack (space.seeFootprint a hit)
  · intro stack
    rcases hit with slot | data
    · have sub := slice_within space.ctx (offset := 16) (bytes := 8)
        (by change _ ≤ 65536; decide) (by decide)
      exact space.stackCtx a stack (sub.2 a slot)
    · exact space.stackQueue a stack data
  · exact hit.elim Or.inr (fun h => .inl (space.queueCtx a h))

end Discv5.SendWhoareyou.RISCV64
