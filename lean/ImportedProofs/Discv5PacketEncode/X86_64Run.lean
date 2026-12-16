import ImportedProofs.Discv5PacketEncode.X86_64Contract

namespace Discv5.PacketEncode.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (read_write_word writeN_outside offset_in)
open Discv5.Copy.X86_64 (Grants)

set_option maxHeartbeats 3400000
set_option maxRecDepth 26000

variable {base : Val} {p : Children} {calls : CallWords} {s : Cpu}

open Crypto.X86_64 (byteView)

variable {l : Layout} {i : Input} {g : Grants}

open EthLibPacket.Networking.Discv5
variable {f : Discv5.PacketEncode.Frame} {a : Authdata}

open Crypto.HMACSHA256 (EncodedByteList)
variable {text : Address → Prop}

open Discv5.NodeAdd.X86_64 (continuation Nonvolatile)
variable {auth : Crypto.Baseline.Authority}

theorem Entry.outside (c : Entry p calls g auth l f i text s) {q : Address}
    (hit : (stack s).Contains q) : f.stack.Contains q := by
  apply c.w.stack.local_range (size := 2424) (by rw [Frame.depth,c.arch]; decide)
  rw [c.ptr]
  exact hit

theorem Entry.rejected (c : Entry p calls g auth l f i text s) (peer : Peer (packetScope l f text)) (tick : Nat)
    (bad : (l.statusChoice i).status ≠ 0) :
    ∃ tr out, Execution p calls g auth l f i text peer tick s tr out ∧
      Restored s out ∧ Outcome l f i text s out := by
  have fits := c.w.stack.upper
  rw [Frame.linkSize,c.arch,c.ptr] at fits
  obtain ⟨_,ops,out,exactOps,path,pc,sp,live,same,status,regs,machine⟩ :=
    rejected_run c.w.valid c.entry c.data fits c.canon bad
  have stable : StackChanges l f text (byteView s.mem) (byteView out.mem) := by
    intro q _ away
    exact same q (fun hit => away (c.outside hit))
  exact ⟨.failed ops,out,⟨bad,exactOps,path⟩,⟨pc,sp,live,regs,(platform_of_kept machine).trans checked_fixed⟩,
    (l.statusChoice i).status,status,failed_result c.w rfl bad stable⟩

theorem Entry.run (c : Entry p calls g auth l f i text s) (copy : Equal Copy.X86_64.requirements)
    (store : Equal StoreBE.X86_64.requirements)
    (peer : Peer (packetScope l f text)) (tick : Nat) :
    ∃ tr out, Execution p calls g auth l f i text peer tick s tr out ∧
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
        (c.host ok) (c.cipher ok) c.canon peer tick
    have publicSize : l.statusChoice i = .write (clear i a).size (resultBytes i a).size := by
      rw [choice,clearSize,wireSize]
    exact ⟨.written tr,out,⟨a,prepared,publicSize,path⟩,⟨pc,sp,live,regs,kept⟩,
      0,code,written_result c.w rfl prepared reference prior frame outputs⟩
  · exact c.rejected peer tick ok

end Discv5.PacketEncode.X86_64
