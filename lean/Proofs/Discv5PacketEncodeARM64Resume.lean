import Proofs.Discv5PacketEncodeARM64Transfer
import Proofs.Discv5PacketEncodeARM64Copy

namespace Discv5.PacketEncode.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (read32_agrees offset_in)

set_option maxHeartbeats 2200000
set_option maxRecDepth 26000

variable {base : Addr} {p : Children} {calls : CallWords} {s : State}

theorem same_grant {m n : Memory} (same : ∀ a, n.perm a = m.perm a)
    (test : Option Perm → Bool) (a : Address) (size : Nat) :
    n.allPerm test a size = m.allPerm test a size := by
  induction size generalizing a with
  | zero => rfl
  | succ size ih => simp only [Memory.allPerm,same,ih]

theorem caller_preserved {m n : Memory} (image : ImageLoaded base calls m)
    (fit : Region.Valid ⟨base,624⟩) (perm : ∀ a, n.perm a = m.perm a)
    (code : ∀ a, Region.Contains ⟨base,624⟩ a → n.cells a = m.cells a) :
    ImageLoaded base calls n := by
  intro i
  obtain ⟨align,exec,encoded⟩ := image i
  refine ⟨align,?_,(read32_agrees (before := m) ?_).trans encoded⟩
  · unfold Memory.canExec
    rwa [same_grant perm]
  · intro j hj
    apply code
    have bound : 4 * i.val + j < 624 := by have := i.isLt; omega
    have inside := offset_in fit (i := 4*i.val+j) bound
    change (⟨base,624⟩ : Region).Contains (base + BitVec.ofNat 64 (4*i.val+j)) at inside
    rwa [BitVec.ofNat_add,← BitVec.add_assoc] at inside

def copyStart (base : Address) (p : Children) (k : Transfer) (s : State) :=
  dispatchTo s p.copy (sitePC base k.resume)

theorem copy_resume (proof : Equal Copy.ARM64.requirements) {k : Transfer}
    (rel : Relocations base p calls) (start : Cursor base calls k.site s)
    (target : k.target p = p.copy) (fit : Region.Valid ⟨base,624⟩)
    (entry : Copy.ARM64.Entry (copyStart base p k s))
    (separate : Region.Disjoint ⟨base,624⟩ ⟨s.readReg64 .x0,(s.readReg64 .x2).toNat⟩) :
    let u := copyStart base p k s
    Path base calls s [(s,.bl (k.disp base p))] u ∧
    ∃ t trace, CopyEffect u t trace ∧ Cursor base calls k.resume t ∧
      t.readReg64 .x0 = s.readReg64 .x0 + s.readReg64 .x2 ∧
      t.sp = s.sp ∧
      (∀ j < (s.readReg64 .x2).toNat, t.mem.read8 (s.readReg64 .x0 + BitVec.ofNat 64 j) =
        s.mem.read8 (s.readReg64 .x1 + BitVec.ofNat 64 j)) := by
  have jump := transfer_path k rel start
  rw [target] at jump
  obtain ⟨t,tr,post⟩ := copy_effect proof entry
  have code (a) (inside : Region.Contains ⟨base,624⟩ a) : t.mem.cells a = s.mem.cells a := by
    apply post.frame
    rintro ⟨j,hj,eq⟩
    exact separate a inside (eq.symm ▸ offset_in entry.outputValid hj)
  have savedSP := congrArg State.sp post.keep
  have ptr : t.sp = s.sp := savedSP
  have ret : t.readReg64 .x0 = s.readReg64 .x0 + BitVec.ofNat 64 (s.readReg64 .x2).toNat := post.cursor
  rw [BitVec.ofNat_toNat] at ret
  exact ⟨jump,t,tr,post,⟨post.run.2.2,post.run.2.1,
    caller_preserved start.image fit post.perm code⟩,ret,ptr,post.bytes⟩

end Discv5.PacketEncode.ARM64
