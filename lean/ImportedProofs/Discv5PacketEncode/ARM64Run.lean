import ImportedProofs.Discv5PacketEncode.ARM64Contract

namespace Discv5.PacketEncode.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (read32_agrees offset_in)

set_option maxHeartbeats 2200000
set_option maxRecDepth 26000

variable {base : Addr} {p : Children} {calls : CallWords} {s : State}

variable {l : Layout} {i : Input}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (stack slot)

theorem Entry.outside (c : Entry p calls l f i text s) {q : Address}
    (hit : (stack s).Contains q) : f.stack.Contains q := by
  apply c.w.stack.local_range (size := 96) (by rw [Frame.depth,c.arch]; decide)
  rw [c.ptr]
  exact hit

theorem Entry.rejected (c : Entry p calls l f i text s) (peer : Peer (packetScope l f text)) (tick : Nat)
    (bad : (l.statusChoice i).status ≠ 0) :
    ∃ tr out, Execution p calls l f i text peer tick s tr out ∧
      Restored s out ∧ Outcome l f i text s out := by
  obtain ⟨_,out,path,pc,sp,live,same,status,regs,reserved,machine⟩ :=
    rejected_run c.w.valid c.entry c.data c.read bad
  have stable : StackChanges l f text s.mem out.mem := by
    intro q _ away
    unfold Memory.read8
    rw [same q (fun hit => away (c.outside hit))]
  exact ⟨.failed (finishTrace s (checkedState l s i) p),out,⟨bad,rfl,path⟩,⟨pc,sp,live,regs,(platform_of_kept machine reserved).trans checked_fixed⟩,
    (l.statusChoice i).status,status,failed_result c.w rfl bad stable⟩

theorem Entry.run (c : Entry p calls l f i text s) (copy : Equal Copy.ARM64.requirements)
    (store : Equal StoreBE.ARM64.requirements)
    (peer : Peer (packetScope l f text)) (tick : Nat) :
    ∃ tr out, Execution p calls l f i text peer tick s tr out ∧
      Restored s out ∧ Outcome l f i text s out := by
  by_cases ok : (l.statusChoice i).status = 0
  · have chosen : ∃ h n, l.statusChoice i = .write h n := by
      cases h : l.statusChoice i <;> rw [h] at ok
      · exact False.elim ((by decide : (6 : Address) ≠ 0) ok)
      · exact False.elim ((by decide : (1 : Address) ≠ 0) ok)
      · exact ⟨_,_,rfl⟩
    obtain ⟨h,n,choice⟩ := chosen
    obtain ⟨a,tr,out,prepared,clearSize,wireSize,reference,path,prior,pc,sp,live,code,regs,kept,outputs,frame⟩ :=
      success_run copy store c.w c.arch c.ptr c.entry c.data choice c.abi c.input
        (c.host ok) (c.cipher ok) peer tick
    have publicSize : l.statusChoice i = .write (clear i a).size (resultBytes i a).size := by
      rw [choice,clearSize,wireSize]
    exact ⟨.written tr,out,⟨a,prepared,publicSize,path⟩,⟨pc,sp,live,regs,kept⟩,
      0,code,written_result c.w rfl prepared reference prior frame outputs⟩
  · exact c.rejected peer tick ok

end Discv5.PacketEncode.ARM64
