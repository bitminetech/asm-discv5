import ImportedProofs.Secp256k1Sign.MountedX86_64

namespace Discv5.IDSign.X86_64
open X86
open Crypto.Baseline (Authority Region BorrowScope)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.P256.PointLoad.X86_64 (Readable Writable)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.Secp256k1.Sign.X86_64 (Initial Front Invocation frame returnSlot orderPool primePool
  borrowScope linkedText ProtectedCode)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)

set_option maxHeartbeats 4000000
set_option maxRecDepth 28000

structure Grants (s : Cpu) (a : Authority) : Prop where
  stackRead : Readable a (stack s)
  stackWrite : Writable a (stack s)
  keyRead : Readable a (callerKey s)
  outputWrite : Writable a (output s)
  continuation : canonical (s.rip + 142#64) = true

theorem order_slice (base : Val) : orderPool base = regionSlice (literals base) 104 32 := by
  simp only [orderPool, regionSlice, literals, primePool, BitVec.add_assoc]
  rfl

namespace Site
variable {layout : LinkLayout} {s child : Cpu} {a : Authority}
variable (h : Site layout s child)
include h

theorem initial (assets : SignImages s (signAddress s.rip layout) a)
    (mem : ImageMemory (signAddress s.rip layout) s child) (g : Grants s a) :
    Initial (signAddress s.rip layout) a child := by
  let base := signAddress s.rip layout
  have valid := h.entry.valid
  have localValid : (frame child).Valid := by
    rw [h.frame_window]
    exact regionSlice_valid _ _ _ valid (by change 920 + 1064 ≤ 2240; decide)
  have table : (orderPool base).Valid := by
    rw [order_slice]
    exact regionSlice_valid _ _ _ assets.table.valid (by change 104 + 32 ≤ 464; decide)
  have sub (p : Val) (hp : (orderPool base).Contains p) : (literals base).Contains p := by
    rw [order_slice] at hp
    exact regionSlice_inside _ 104 32 assets.table.valid (by change 104 + 32 ≤ 464; decide) p hp
  refine ⟨h.start,h.live,⟨localValid,fun p hp => g.stackRead.grant p (h.frame_inside p hp)⟩,
    ⟨localValid,fun p hp => g.stackWrite.grant p (h.frame_inside p hp)⟩,?_,?_,
    ⟨table, fun p hp => assets.table.grant p (sub p hp)⟩,?_,?_,?_,?_,?_,assets.reject⟩
  · rw [h.key_eq]; exact g.keyRead
  · rw [h.return_window]
    have fit : 1984 + 8 ≤ (stack s).bytes := by change 1984 + 8 ≤ 2240; decide
    exact ⟨regionSlice_valid _ _ _ valid fit,
      fun p hp => g.stackRead.grant p (regionSlice_inside _ _ _ valid fit p hp)⟩
  · rw [h.key_eq]; exact h.frame_inside.away h.entry.keySeparate
  · rw [h.frame_window,h.return_window]
    exact regionSlices_disjoint _ _ _ _ _ valid (by decide) (by change 1984 + 8 ≤ 2240; decide)
  · exact fun p hp => assets.separate p (h.frame_inside p hp.1) (.inr (sub p hp.2))
  · have eq := (constant assets mem 104 (by decide)).trans assets.order
    rw [order_slice]
    simp only [Crypto.P256.ModAdd.X86_64.readLimbs]
    exact eq
  · rw [h.link]; exact g.continuation

theorem front (assets : SignImages s (signAddress s.rip layout) a)
    (mem : ImageMemory (signAddress s.rip layout) s child) (g : Grants s a) :
    Front false .linux (signAddress s.rip layout) a child := by
  exact ⟨h.initial assets mem g, (assets.scalar child mem).point.code, h.caller⟩

theorem invocation (assets : SignImages s (signAddress s.rip layout) a)
    (mem : ImageMemory (signAddress s.rip layout) s child) (g : Grants s a)
    (forward : child.flags.df = false) :
    Invocation false .linux (signAddress s.rip layout) a child := by
  refine ⟨h.front assets mem g, h.loader assets mem forward, ⟨h.digest_valid, ?_⟩, ?_,
    h.area, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun p hp => g.stackRead.grant p (h.digest_inside p hp)
  · rw [h.output_eq]; exact g.outputWrite
  · intro i
    rw [h.destination]
    have inside := caller_region_contains_offset _ assets.table.valid (104 + i.val)
      (by change 104 + i.val < 464; omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at inside
    have far := caller_outside_delta _ h.entry.outputValid _ (fun hit => assets.output _ ⟨hit,inside⟩)
    exact Nat.le_trans (by decide : 32 ≤ 64) far
  · rw [h.key]; exact h.entry.keyAligned
  · rw [h.hash]
    have low := h.entry.stackSize
    have align := h.entry.alignment
    bv_omega
  · rw [h.destination]; exact h.entry.outputAligned
  · rw [h.key_eq,h.output_eq]; exact h.entry.apart
  · rw [h.output_eq]; exact h.digest_inside.away h.entry.outputSeparate
  · rw [h.key_eq]; exact h.work_inside.away h.entry.keySeparate
  · rw [h.work_window,h.digest_window]
    exact regionSlices_disjoint _ _ _ _ _ h.entry.valid
      (by decide) (by change 2152 + 32 ≤ 2240; decide)

end Site
end Discv5.IDSign.X86_64
