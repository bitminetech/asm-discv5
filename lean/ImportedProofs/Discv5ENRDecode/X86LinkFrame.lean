import ImportedProofs.Discv5ENRDecode.X86CopySlice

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

open Discv5.Baseline (Region)
open Discv5.Copy.X86_64
open Discv5.Bucket.X86_64 (offset_in)
open Rlp.Reference (Record)

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000



variable {e : Edge} {src dst : Val} {n : Nat}

open Discv5.Bucket.X86_64 (writeN_outside)

variable {extent : Nat} {events : List Observation}

theorem Edge.unchanged (e : Edge) (r : ParseRegisters s t)
    (h : ClearRights base layout a s) {start : Val} {size : Nat}
    (away : ∀ i < size, ¬(clearLink s).Contains (start + BitVec.ofNat 64 i)) :
    Unchanged t.mem (e.enter layout base t).mem start size := by
  intro i inside
  rw [Edge.enter]
  dsimp only
  rw [r.push, Mem.writeSize]
  apply writeN_outside
  intro j hj eq
  apply away i inside
  rw [eq]; exact offset_in h.linkValid hj

theorem Edge.frame (e : Edge) (r : ParseRegisters s t)
    (h : ParseMapping base layout a s extent off wire) : KeepsFrame s t.mem (e.enter layout base t).mem := by
  constructor
  · apply e.unchanged r h.toClearRights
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
  · exact e.unchanged r h.toClearRights fun _ hi => h.separateLink _ (offset_in h.window hi)
  · apply e.unchanged r h.toClearRights
    intro i hi member
    have sep := (List.pairwise_cons.mp h.placement.2.2.2.2.2.1.1).1 (tableRegion s)
      (show tableRegion s ∈ [tableRegion s] from .head _)
    have valid : (Discv5.Baseline.Region.mk (itemsPtr s) 9624).Valid := h.tableValid
    exact sep _ ⟨h.placement.2.2.2.2.1 _ member, offset_in valid hi⟩

theorem Edge.output (e : Edge) (r : ParseRegisters s t) (h : ClearRights base layout a s) :
    Unchanged t.mem (e.enter layout base t).mem (outputBase s) 3208 :=
  e.unchanged r h fun _ hi hit => h.apartLink _ hit (offset_in h.outputValid hi)

theorem Edge.field_frame (e : Edge) (r : ParseRegisters s t) (h : ParseMapping base layout a s extent off wire)
    (w : WireRights s a base layout off wire) : FieldFrame s off wire t.mem (e.enter layout base t).mem := by
  refine ⟨e.frame r h, ?_, (e.output r h.toClearRights).word (j := 72) (by decide)⟩
  apply e.unchanged r h.toClearRights
  intro i inside link
  exact (w.protectedPayload i inside).1 (h.placement.2.2.2.2.1 _ link)

theorem Copied.key_frame
    (c : Copied base layout a .key t u src (compressedPtr s) 33 events)
    (r : ScanState s t a off wire rows)
    (h : ParseMapping base layout a s extent off wire) (o : OutputRights s a off wire)
    (w : WireRights s a base layout off wire) :
    ScanState s u a off wire rows ∧ u.regs.get .r15 = t.regs.get .r15 ∧
    FieldFrame s off wire t.mem u.mem := by
  have push := Edge.key.field_frame r.regs h w
  have c' : ChangesOnly (Edge.key.enter layout base t).mem u.mem
      (outputBase s + BitVec.ofNat 64 32) 33 := c.changes
  have size : 32 + 33 ≤ 3208 := by decide
  obtain ⟨frame, data⟩ := c'.output h.toCountRights o size
  have all := push.trans ⟨frame, data, c'.same_word size (by decide : 72 + 8 ≤ 3208) (by decide)⟩
  have root := congrArg (fun z : Cpu => z.regs.r14) c.saved
  have ptr := congrArg (fun z : Cpu => z.regs.r13) c.saved
  have cursor := congrArg (fun z : Cpu => z.regs.r15) c.saved
  exact ⟨all.scan (u := u) r (c.after r.regs) root ptr, cursor, all⟩

end Discv5.ENRDecode.X86_64
