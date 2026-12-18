import ImportedProofs.Discv5OnMessagePacket.ARM64Back
import ImportedProofs.Discv5OnMessagePacket.ARM64Serial
import ImportedProofs.Discv5OnMessagePacket.ARM64SendRun
import ImportedProofs.Discv5OnMessagePacket.ARM64MintRun
import ImportedProofs.Discv5OnMessagePacket.ARM64Handle

namespace Discv5.OnMessagePacket.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open PacketEncode (SameBytes)


variable {s t : State}

open Crypto.AES128CTR.ARM64 (NativeReturn)
open Crypto.ARM64.Imported (ModeledCPUABI)

theorem decrypt_back (abi : NativeReturn s t) : Back s t :=
  ⟨abi.pc,abi.stack,abi.running,abi.saved 11,abi.saved 2,abi.saved 3,abi.saved 4⟩

theorem mint_back {es} (run : ChallengeNew.ARM64.Completed s t es)
    (abi : ModeledCPUABI s t) : Back s t :=
  ⟨run.returned,abi.stack,run.live,congrFun abi.nonvolatile 10,congrFun abi.nonvolatile 1,
    congrFun abi.nonvolatile 2,congrFun abi.nonvolatile 3⟩

theorem send_back (abi : SendWhoareyou.ARM64.SavedABI s t) : Back s t := by
  obtain ⟨pc,sp,live,saved⟩ := abi
  exact ⟨pc,sp,live,saved 11,saved 2,saved 3,saved 4⟩

theorem dispatch_back (abi : OnPing.ARM64.Returned s t) : Back s t :=
  ⟨abi.pc,abi.sp,abi.running,abi.saved 28 (by decide) (by decide),
    abi.saved 19 (by decide) (by decide),abi.saved 20 (by decide) (by decide),
    abi.saved 21 (by decide) (by decide)⟩

end Discv5.OnMessagePacket.ARM64
