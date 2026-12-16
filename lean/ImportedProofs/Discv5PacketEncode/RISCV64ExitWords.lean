import ImportedProofs.Discv5PacketEncode.RISCV64Operands
import ImportedProofs.Discv5PacketEncode.RISCV64PostHost

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view advanceData)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.Copy.RISCV64 (pointer count sourcePointer)

set_option maxHeartbeats 3400000
set_option maxRecDepth 32000

variable {linked : LinkedImage} {base stop : Address} {p : Placement} {s : Machine}

variable {l : Layout} {i : Input}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}

open Discv5.LogDistance.RISCV64 (link)
open Discv5.Bucket.RISCV64 (stackPointer snapshot)

theorem exit_words {t : Machine}
    (entry : SaveEntry linked p s base (link s))
    (distinct : DistinctSlots p s)
    (arch : f.isa = .riscv64) (ptr : f.sp = stackPointer s)
    (route : Routing (initialArgs p base l s i) (checkedState linked p base l s i))
    (frame : ReturnFrame l f text (ramView p (checkedState linked p base l s i)) (ramView p t)) :
    ∀ k < 13, mappedBytes (view p t) (slotAddress s k) 8 = snapshot s k := by
  obtain ⟨_,_,saved⟩ := saved_at_exit entry distinct l.head l.dest l.key l.message.base
    l.packet.base i.flag.toBitVec route
  have loc : f.saved.base = (stack s).base := by
    simp only [Frame.saved,Frame.slot,Frame.low,Frame.depth,arch,ptr]
    change stackPointer s - 4064#64 + 1600#64 = stackPointer s - 2464#64
    rw [BitVec.sub_eq_add_neg,BitVec.sub_eq_add_neg,BitVec.add_assoc]; rfl
  intro k hk
  have word := frame.saved.word (8*k) (by rw [Frame.saved,arch]; change 8*k+8 ≤ 112; omega)
  rw [loc,view_word,view_word] at word
  exact word.trans (saved k hk)

end Discv5.PacketEncode.RISCV64
