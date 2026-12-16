import ImportedProofs.Discv5SendMessage.RISCV64Resume
import ImportedProofs.Discv5SendMessage.Transfer

namespace Discv5.SendMessage.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {p : Placement} {s : Machine} {j : Nat} {code : Address → Prop}

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.PacketEncode.RISCV64 (seqPlacement)
variable {t : Machine}

def UniqueData (p : Placement) (l : Layout) (code : Address → Prop) :=
  ∀ q b, (scope l code).protected q → l.scratch.Contains b → p.physical q = p.physical b → q = b

theorem copy_frame {base : Address} {trace} (v : l.Valid i) (unique : UniqueData p l code)
    (dst : Copy.RISCV64.pointer s = l.outgoingId.base) (len : (Copy.RISCV64.output s).size = 32)
    (run : PacketEncode.RISCV64.CopyEffect (copyPlacement p) base s t trace) :
    Changes (scope l code).protected (ramView p s) (ramView p t) l.outgoingId.Contains := by
  intro q held outside
  apply congrArg (fun x => Option.getD x 0) (run.frame (p.physical q).toNat ?_)
  rintro ⟨k,hk,eq⟩
  rw [len] at hk
  have byte := caller_region_contains_offset _ (copied_area v).1 k hk
  have equal : p.physical q = p.physical (l.outgoingId.base + BitVec.ofNat 64 k) := by
    rw [← dst]
    exact BitVec.eq_of_toNat_eq eq
  exact outside ((unique q _ held ((copied_area v).2 _ byte) equal).symm ▸ byte)

theorem prefix_frame {base : Address} {trace} (v : l.Valid i) (unique : UniqueData p l code)
    (dst : StoreBE.RISCV64.pointer s = l.nonce.base) (len : (StoreBE.RISCV64.output s).size = 4)
    (run : PrefixEffect (seqPlacement p) base s t trace) :
    Changes (scope l code).protected (ramView p s) (ramView p t) (noncePrefix l).Contains := by
  intro q held outside
  apply congrArg (fun x => Option.getD x 0) (run.frame (p.physical q).toNat ?_)
  rintro ⟨k,hk,eq⟩
  rw [len] at hk
  have byte := caller_region_contains_offset _ (count_area v).1 k hk
  have equal : p.physical q = p.physical (l.nonce.base + BitVec.ofNat 64 k) := by
    rw [← dst]
    exact BitVec.eq_of_toNat_eq eq
  exact outside ((unique q _ held ((count_area v).2 _ byte) equal).symm ▸ byte)

end Discv5.SendMessage.RISCV64
