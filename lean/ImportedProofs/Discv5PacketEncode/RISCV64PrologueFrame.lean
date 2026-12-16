import ImportedProofs.Discv5PacketEncode.RISCV64Operands
import ImportedProofs.Discv5PacketEncode.RISCV64BodyHost
import ImportedProofs.Discv5PacketEncode.BeforeBody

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
open Discv5.Bucket.RISCV64 (stackPointer)

theorem checked_stack (w : Workspace l f i text)
    (arch : f.isa = .riscv64) (ptr : f.sp = stackPointer s)
    (entry : SaveEntry linked p s base (link s))
    (unique : UniqueBacking p l f text)
    (route : Routing (initialArgs p base l s i) (checkedState linked p base l s i)) :
    let t := checkedState linked p base l s i
    t.regs.get? .x2 = some f.workingSP ∧ StackChanges l f text (ramView p s) (ramView p t) := by
  let t := checkedState linked p base l s i
  have inside (q : Address) (hit : (stack s).Contains q) : f.stack.Contains q := by
    apply w.stack.local_range (size := 2464) (by rw [Frame.depth,arch]; decide)
    rw [ptr]
    exact hit
  let start := pushState p s base 13
  obtain ⟨_,_,_,_,_,_,_,ptr',mem⟩ := input_abi start base l.head l.dest l.key l.message.base
    l.packet.base i.flag.toBitVec
  have sp : start.regs.get? .x2 = some (stack s).base := push_sp p s base 13
  have same : t.mem = start.mem := route.memory.trans mem
  constructor
  · rw [Frame.workingSP,Frame.privateSize,arch,ptr]
    exact (route.keeps .x2 (by decide)).trans (ptr'.trans sp)
  · intro q on outside
    have safe : ¬OwnsPhysical p s (p.physical q) := by
      rintro ⟨addr,hit,e⟩
      have held := inside _ hit
      exact outside ((unique q on addr (.inl held) (congrArg BitVec.toNat e)).symm ▸ held)
    change (t.mem[(p.physical q).toNat]?).getD 0 = (s.mem[(p.physical q).toNat]?).getD 0
    rw [same]
    exact congrArg (fun x => x.getD 0) ((setup entry).2.2.2.outside _ safe)

end Discv5.PacketEncode.RISCV64
