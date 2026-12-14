import ImportedProofs.Discv5ENRDecode.X86Unchanged

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted DataGrants)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC Returned)

open Discv5.Bucket.X86_64 (offset_in writeN_outside)
open Discv5.LoadBE.X86_64 (Access)
open Rlp.Reference (Record)

variable {base : Val} {layout : LinkLayout} {a : Authority} {s t u : Cpu}
  {e : Edge} {n : Nat} {ptr : Val}

variable {wire : ByteArray} {off extent : Nat} {events : List Access} {rows : Array Record}

theorem Loaded.unchanged (l : Loaded base layout a e t u n events) (r : ParseRegisters s t)
    (h : ClearRights base layout a s) {start : Val} {size : Nat}
    (away : ∀ i < size, ¬(clearLink s).Contains (start + BitVec.ofNat 64 i)) :
    Unchanged t.mem u.mem start size := by
  intro i inside
  rw [l.memory, Edge.enter]
  dsimp only
  rw [r.push, Mem.writeSize]
  apply writeN_outside
  intro j hj eq
  apply away i inside
  rw [eq]; exact offset_in h.linkValid hj

theorem Loaded.frame (l : Loaded base layout a e t u n events) (r : ParseRegisters s t)
    (h : ParseMapping base layout a s extent off wire) : KeepsFrame s t.mem u.mem := by
  constructor
  · apply l.unchanged r h.toClearRights
    intro i inside member
    have near := member.2
    change (localBase s + BitVec.ofNat 64 i).toNat < (callSlot s).toNat + 8 at near
    have room := h.stackRoom
    unfold localBase callSlot at near
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_sub_of_le
      (show 104#64 ≤ s.regs.get .rsp from BitVec.le_def.mpr (by change 104 ≤ _; omega)),
      BitVec.toNat_sub_of_le (show 112#64 ≤ s.regs.get .rsp from BitVec.le_def.mpr
        (by change 112 ≤ _; omega))] at near
    change ((s.regs.get .rsp).toNat - 104 + i % 2^64) % 2^64 < (s.regs.get .rsp).toNat - 112 + 8 at near
    rw [Nat.mod_eq_of_lt (by omega : i < 2^64), Nat.mod_eq_of_lt (by omega :
      (s.regs.get .rsp).toNat - 104 + i < 2^64)] at near
    omega
  · exact l.unchanged r h.toClearRights fun _ hi => h.separateLink _ (offset_in h.window hi)
  · apply l.unchanged r h.toClearRights
    intro i hi member
    have sep := (List.pairwise_cons.mp h.placement.2.2.2.2.2.1.1).1 (tableRegion s)
      (show tableRegion s ∈ [tableRegion s] from .head _)
    have valid : (Discv5.Baseline.Region.mk (itemsPtr s) 9624).Valid := h.tableValid
    exact sep _ ⟨h.placement.2.2.2.2.1 _ member, offset_in valid hi⟩

theorem Loaded.root (l : Loaded base layout a e t u n events) (r : AtRoot s t rows)
    (h : ParseMapping base layout a s extent off wire) : AtRoot s u rows :=
  (l.frame r.regs h).root r (l.after r.regs)
    (by have kept := congrArg (fun regs : Regs => regs.r14) l.returns.registers; exact kept)

end Discv5.ENRDecode.X86_64
