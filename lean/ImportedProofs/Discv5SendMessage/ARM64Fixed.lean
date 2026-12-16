import ImportedProofs.Discv5SendMessage.ARM64Minor

namespace Discv5.SendMessage.ARM64
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : State} {j : Nat} {code : Address → Prop}


variable {base : Address} {next : Site} {child t : State}


open PacketEncode.ARM64 (fixedRegs)

theorem copy_fixed {trace}
    (run : PacketEncode.ARM64.CopyEffect child t trace) :
    fixedRegs t = fixedRegs child :=
  by
    have h := congrArg fixedRegs run.keep
    exact h

theorem prefix_fixed {trace}
    (run : PrefixEffect (childPC base .storeBE) child t trace) :
    fixedRegs t = fixedRegs child := by
  have h := congrArg fixedRegs run.keep
  exact h

theorem draw_fixed (abi : Crypto.ARM64.Imported.ModeledCPUABI child t) :
    fixedRegs t = fixedRegs child :=
  Prod.ext abi.vectors (Prod.ext abi.fpsr (Prod.ext abi.threadPointer (congrFun abi.nonvolatile 0)))

end Discv5.SendMessage.ARM64
