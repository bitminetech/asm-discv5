import ImportedProofs.Discv5SendWhoareyouRISCV64.MaskLoan

namespace Discv5.SendWhoareyou.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Keccak256 (byteLength)
open Crypto.ChaCha20 (atByte)
open Discv5.Reseed.RISCV64
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.SendPacket.RISCV64 (Transcript TextLoan)
open Crypto.AES128CTR.RISCV64 (wrapperSuccessEvents)
open Discv5.Baseline (Region)

set_option maxRecDepth 24000
set_option maxHeartbeats 1400000
attribute [local irreducible] Fragment.run Fragment.events Arm64.Memory.read64 Arm64.Memory.read8

structure Program where
  binary : Binary
  base : Addr
  layout : TranslatedMemory
  place : Placement
  copy : CopySegment → Discv5.Copy.RISCV64.Placement

def Writable (s : CPU) (actual : Nat) (a : Addr) : Prop :=
  (scratch s).Contains a ∨ (privateStack s).Contains a ∨ (queueRegion s actual).Contains a

def writablePhysical (layout : TranslatedMemory) (s : CPU) (actual : Nat) (phys : Addr) : Prop :=
  ∃ a, Writable s actual a ∧ layout.backing a = phys

structure NativeEntry (g : Program) (s : CPU) (m : RegisterMachine) (actual : Nat)
    (challenge : Challenge) : Prop where
  initial : VirtualState g.layout m s
  pc : s.pc = g.base
  platform : PeerPlatform g.layout g.place.ordinary m s
  owns : ∀ a, g.layout.owned a → writablePhysical g.layout s actual a
  caller : CallerText g.binary g.base s s
  seen : ∀ i < byteLength g.binary.chunks, g.layout.observed (g.base + BitVec.ofNat 64 i)
  textCtx : ∀ i < byteLength g.binary.chunks, ¬(scratch s).Contains (g.base + BitVec.ofNat 64 i)
  textStack : ∀ i < byteLength g.binary.chunks, ¬(privateStack s).Contains (g.base + BitVec.ofNat 64 i)
  even : (s.reg 1).toNat % 2 = 0
  access : DataAccess s
  record : ChallengeLoan s challenge
  mask : MaskImage (Callee.ctr.target g.binary g.base) s g.layout
  space : QueueSpace g.binary g.base s g.layout g.place actual
  isolation : QueueIsolation g.binary g.base s actual g.layout
  queue : QueuePlatform g.binary g.base s g.place actual m
  queueCtx : ∀ a, TextLoan (Callee.sendPacket.target g.binary g.base) a → ¬(scratch s).Contains a
  copies : ∀ seg, SegmentCopyLoan (g.copy seg) g.binary g.base seg s g.layout g.place.ordinary
  copyRAM : ∀ seg, SegmentPlatform (g.copy seg) g.binary g.base seg s g.layout g.place.ordinary m

variable {g : Program} {s t : CPU} {m : RegisterMachine} {actual : Nat} {challenge : Challenge}

theorem NativeEntry.text (entry : NativeEntry g s m actual challenge)
    (pre : Carried s t g.layout) (rights : SamePermission s t) :
    CallerText g.binary g.base s t :=
  entry.caller.after rights (fun i hi => pre.original entry.space.validStack (entry.seen i hi)
    (entry.textStack i hi) (.inl (entry.textCtx i hi)))

theorem NativeEntry.copyCode (entry : NativeEntry g s m actual challenge)
    (call : Callee) (addr : call.target g.binary g.base = Callee.copyHeader.target g.binary g.base)
    (i : Fin Discv5.Copy.RISCV64.imageBytes.length) :
    let a := call.target g.binary g.base + BitVec.ofNat 64 i.val
    g.layout.observed a ∧ ¬(scratch s).Contains a ∧ ¬(privateStack s).Contains a ∧
      s.mem.read8 a = Discv5.Copy.RISCV64.imageBytes[i.val] := by
  dsimp only
  rw [addr, ← queue_copy_address]
  have h : TextLoan (Callee.sendPacket.target g.binary g.base)
      (Discv5.SendPacket.RISCV64.copyPC (Callee.sendPacket.target g.binary g.base) +
        BitVec.ofNat 64 i.val) := .inr (.inr (region_byte entry.space.image.copy i.isLt))
  exact ⟨entry.space.seeCode _ h, entry.queueCtx _ h, (entry.space.code _ h).1,
    entry.space.image.copyBytes i⟩

theorem same_copy (binary : Binary) (base : Addr) (seg : CopySegment) :
    seg.callee.target binary base = Callee.copyHeader.target binary base := by
  unfold Callee.target
  apply congrArg (fun offset => base + offset)
  cases binary <;> cases seg <;> decide +kernel

theorem NativeEntry.copyText (entry : NativeEntry g s m actual challenge)
    (pre : Carried s t g.layout) (seg : CopySegment) :
    CopyText g.layout (seg.callee.target g.binary g.base) t := by
  intro i
  obtain ⟨obs, ctx, stack, data⟩ := entry.copyCode _ (same_copy _ _ seg) i
  exact ⟨obs, (pre.original entry.space.validStack obs stack (.inl ctx)).trans data⟩

theorem write_range {r : Region} (valid : r.Valid)
    (write : ∀ a, r.Contains a → s.mem.canWrite a 1 = true) {n : Nat} (bound : n ≤ r.size) :
    s.mem.canWrite r.base n = true := by
  apply (Crypto.ARM64.Imported.allPerm_true_iff _ (fun p => p.w && !p.x) _ _).mpr
  intro i hi
  have ok := write _ (region_byte valid (Nat.lt_of_lt_of_le hi bound))
  simpa only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Bool.and_true] using ok

theorem read_range (a : Addr) (n : Nat)
    (read : ∀ i < n, s.mem.canRead (a + BitVec.ofNat 64 i) 1 = true) :
    s.mem.canRead a n = true := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have first : s.mem.canRead a 1 = true := by simpa using read 0 (by omega)
    have rest := ih (a + 1#64) (by
      intro i hit
      rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      exact read _ (by omega))
    simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
      Bool.and_eq_true] at first rest ⊢
    exact ⟨⟨first.1.1, rest.1⟩, first.2.1, rest.2⟩

theorem NativeEntry.slots (entry : NativeEntry g s m actual challenge) :
    ∀ u ∈ saveLocations, s.mem.canRead (s.reg 2#5 - 112#64 + BitVec.ofNat 64 u.2) 8 = true := by
  intro u hu
  apply read_range
  intro i hi
  have frame := spill_inside (current := Fragment.header.run s) entry.space.lower
    (header_arguments s).2.1 u hu i hi
  rw [(header_arguments s).2.1] at frame
  exact entry.access.stackRead _ ((callerFrame_inside entry.space.validStack).2 _ frame)

end Discv5.SendWhoareyou.RISCV64
