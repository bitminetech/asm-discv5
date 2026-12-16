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

theorem copy_resume {trace}
    (call : FieldCall s child l .copy base next code)
    (run : PacketEncode.ARM64.CopyEffect child t trace) : Resumed l s t base next := by

  exact ⟨run.run.2.1.trans call.link,run.run.2.2,⟨
    (congrArg (fun z : State => z.readReg64 (.gpr 28)) run.keep).trans call.work,
    (congrArg (fun z : State => z.readReg64 (.gpr 19)) run.keep).trans call.peer,
    (congrArg (fun z : State => z.readReg64 (.gpr 20)) run.keep).trans call.endpoint,
    (congrArg (fun z : State => z.readReg64 (.gpr 23)) run.keep).trans call.state,
    (congrArg (fun z : State => z.readReg64 (.gpr 22)) run.keep).trans call.head,
    (congrArg State.sp run.keep).trans call.sp⟩,
    (congrArg (fun z : State => z.readReg64 (.gpr 21)) run.keep).trans call.slot,
    (congrArg (fun z : State => z.readReg64 (.gpr 24)) run.keep).trans call.probe⟩

theorem prefix_resume {trace}
    (call : FieldCall s child l .storeBE base next code)
    (run : PrefixEffect (childPC base .storeBE) child t trace) : Resumed l s t base next := by

  exact ⟨run.run.returns.trans call.link,run.live,⟨
    (congrArg (fun z : State => z.readReg64 (.gpr 28)) run.keep).trans call.work,
    (congrArg (fun z : State => z.readReg64 (.gpr 19)) run.keep).trans call.peer,
    (congrArg (fun z : State => z.readReg64 (.gpr 20)) run.keep).trans call.endpoint,
    (congrArg (fun z : State => z.readReg64 (.gpr 23)) run.keep).trans call.state,
    (congrArg (fun z : State => z.readReg64 (.gpr 22)) run.keep).trans call.head,
    run.sp.trans call.sp⟩,
    (congrArg (fun z : State => z.readReg64 (.gpr 21)) run.keep).trans call.slot,
    (congrArg (fun z : State => z.readReg64 (.gpr 24)) run.keep).trans call.probe⟩

end Discv5.SendMessage.ARM64
