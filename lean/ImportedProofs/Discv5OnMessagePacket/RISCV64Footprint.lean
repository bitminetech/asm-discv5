import Proofs.Discv5BucketRISCV64RAM
import Proofs.Discv5NodeAddRISCV64BucketLease

namespace Discv5.OnMessagePacket.RISCV64

open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement Access Frame OwnsPhysical patchWord patch_word_frame)
open Discv5.NodeAdd.RISCV64 (Kept bucket_kept)

set_option maxRecDepth 32000

/-- The save area and the physical bytes of the stores recorded in this segment. -/
def NativeBytes (p : Placement) (initial : Machine) (ops : List Access) (q : Address) : Prop :=
  OwnsPhysical p initial q ∨ ∃ e ∈ ops, ∃ a n, e.write = some (a,n) ∧
    ∃ k < n, q = p.physical a + BitVec.ofNat 64 k

structure NativeFrame (p : Placement) (initial s t : Machine) (ops : List Access) : Prop where
  kept : Kept s t
  ram : RAMFrame (NativeBytes p initial ops) s t

variable {p : Placement} {initial s t : Machine} {ops : List Access}

theorem NativeFrame.same (memory : t.mem = s.mem) (k : Kept s t) :
    NativeFrame p initial s t ops := ⟨k,RAMFrame.same memory⟩

theorem NativeFrame.save (f : Frame p initial t) :
    NativeFrame p initial initial t ops :=
  ⟨bucket_kept f.stable.1,fun q away => f.outside q (fun own => away (.inl own)),f.stable.2.present⟩

theorem NativeFrame.store (a value : Address) (k : Kept s t)
    (wrote : ∃ e ∈ ops, e.write = some (a,8))
    (mem : t.mem = (patchWord s (p.physical a) value).mem) :
    NativeFrame p initial s t ops := by
  obtain ⟨e,he,hw⟩ := wrote
  refine ⟨k,?_⟩
  change RAMCells _ s.mem t.mem
  rw [mem]
  exact patch_word_frame (s := s) (physical := p.physical a) (value := value)
    (fun j hj => Or.inr ⟨e,he,a,8,hw,j,hj,rfl⟩)

end Discv5.OnMessagePacket.RISCV64
