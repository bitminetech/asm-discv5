import ImportedProofs.Discv5SendMessage.RISCV64QueueArea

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

open Discv5.SendPacket.RISCV64
open Discv5.Bucket.RISCV64 (savedGpr)
variable {base : Address} {prior : Machine}

structure QueueHost (l : Layout) (code : Address → Prop) (p : Placement) (base : Address) (s : Machine) : Prop where
  platform : Boundary p s base
  alignment : base.toNat % 4 = 0
  callerValid : (SendPacket.RISCV64.callerCode base).Valid
  callerLoaded : SendPacket.RISCV64.Loaded (view p s) base
  actionValid : (Discv5.Action.RISCV64.callerCode (actionPC base)).Valid
  actionLoaded : Discv5.Action.RISCV64.Loaded p s (actionPC base)
  zeroValid : (Discv5.Action.RISCV64.calleeCode (actionPC base)).Valid
  zeroLoaded : Discv5.Zero.RISCV64.CodeLoaded (Discv5.Action.RISCV64.zeroPlacement p) s
    (Discv5.Action.RISCV64.target (actionPC base))
  copyValid : (Discv5.Copy.RISCV64.codeRegion (copyPC base)).Valid
  copyLoaded : Discv5.Copy.RISCV64.CodeLoaded (SendPacket.RISCV64.copyPlacement p) (copyPC base) s
  codeBelow : 5696 ≤ base.toNat
  linkAligned : (link s).toNat % 2 = 0
  linkExecutable : p.executable (link s)
  saved : ∀ i < 13, ∃ value, savedGpr s i = some value
  text : ∀ q, TextLoan base q → code q
  linkOutside : ¬TextLoan base (link s)
  resume : code (link s)
  unique : ∀ x y, (scope l code).protected x → privateArea l y →
    p.physical x = p.physical y → x = y

end Discv5.SendMessage.RISCV64
