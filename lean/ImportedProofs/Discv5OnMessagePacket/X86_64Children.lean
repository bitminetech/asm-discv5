import ImportedProofs.Discv5OnMessagePacket.X86_64Back
import ImportedProofs.Discv5OnMessagePacket.X86_64Serial
import ImportedProofs.Discv5OnMessagePacket.X86_64SendRun
import ImportedProofs.Discv5OnMessagePacket.X86_64MintRun
import ImportedProofs.Discv5OnMessagePacket.X86_64Handle

namespace Discv5.OnMessagePacket.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open PacketEncode (SameBytes)
open Crypto.X86_64 (byteView)


variable {s t : Cpu}

theorem decrypt_back (abi : MessageDecrypt.X86_64.Returned s t) : Back s t :=
  ⟨abi.pc,abi.stack,abi.live,abi.saved .r15 (by decide),abi.saved .rbx (by decide),
    abi.saved .rbp (by decide),abi.saved .r12 (by decide)⟩

theorem mint_back (abi : ChallengeNew.X86_64.ABI s t) : Back s t := by
  obtain ⟨pc,sp,live,saved,_⟩ := abi
  exact ⟨pc,sp,live,saved 5,saved 0,saved 1,saved 2⟩

theorem send_back (abi : SendWhoareyou.X86_64.Returned s t) : Back s t :=
  ⟨abi.link,abi.stack,abi.live,abi.r15,abi.rbx,abi.rbp,abi.r12⟩

theorem dispatch_back (abi : OnPing.X86_64.Returned s t) : Back s t := by
  obtain ⟨bx,bp,r12,_,_,r15⟩ := abi.saved
  exact ⟨abi.pc,abi.sp,abi.running,r15,bx,bp,r12⟩

theorem platform_forward (fixed : Crypto.X86_64.platformState t = Crypto.X86_64.platformState s) :
    t.flags.df = s.flags.df :=
  congrArg (fun x => x.2.2.2.2.2) fixed

end Discv5.OnMessagePacket.X86_64
