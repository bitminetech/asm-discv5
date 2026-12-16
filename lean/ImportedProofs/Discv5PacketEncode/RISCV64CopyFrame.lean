import ImportedProofs.Discv5PacketEncode.WriteFrame
import ImportedProofs.Discv5PacketEncode.RISCV64PayloadRun

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.Copy.RISCV64 (pointer count sourcePointer)

set_option maxHeartbeats 2400000
set_option maxRecDepth 32000

variable {linked : LinkedImage} {base stop : Address} {p : Placement} {s : Machine}

variable {l : Layout} {f : Discv5.PacketEncode.Frame} {text : Address → Prop}
    {dst len : Address} {k : Transfer}

/-- An owned write cannot alias another protected virtual byte. -/
def UniqueBacking (p : Placement) (l : Layout) (f : Discv5.PacketEncode.Frame)
    (text : Address → Prop) : Prop :=
  ∀ x, (packetScope l f text).protected x → ∀ y, (packetScope l f text).exclusive y →
    (p.physical x).toNat = (p.physical y).toNat → x = y

theorem copy_frame {t : Machine} {trace}
    (effect : CopyEffect (copyPlacement p) (base + (-3216 : Address)) (copyStart linked base k s) t trace)
    (dest : pointer s = dst) (length : count s = len)
    (fit : Region.Valid ⟨dst,len.toNat⟩)
    (unique : UniqueBacking p l f text)
    (owned : ∀ q, Region.Contains ⟨dst,len.toNat⟩ q → (packetScope l f text).exclusive q) :
    WriteFrame l f text (ramView p s) (ramView p t) ⟨dst,len.toNat⟩ := by
  let child := copyStart linked base k s
  have addr : pointer child = dst := by
    rw [← dest]
    simp [pointer,child,copyStart,dispatchTo,read_put_other]
  have n : count child = len := by
    rw [← length]
    simp [count,child,copyStart,dispatchTo,read_put_other]
  refine ⟨fit,?_⟩
  intro q h _ outside
  have away : ¬Copy.RISCV64.outputBacking (copyPlacement p) child (p.physical q).toNat := by
    rintro ⟨j,inside,eq⟩
    change j < (count child).toNat at inside
    rw [n] at inside
    rw [addr] at eq
    have hit := offset_in_region fit inside
    exact outside ((unique q h _ (owned _ hit) eq).symm ▸ hit)
  have same := effect.frame _ away
  exact congrArg (fun o : Option (BitVec 8) => o.getD 0) same

end Discv5.PacketEncode.RISCV64
