import ImportedProofs.Discv5PacketEncode.X86_64StackData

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


theorem entry_data (entry : Entry p calls g auth l f i text s) :
    localData (entryTrace s i.flag.toBitVec) = spillOperands f ++ [.data false (l.head + 32#64) 8] := by
  change localData (prologueTrace s 6) ++
    [Touch.data false (s.regs.rdi + 0#64 + 32#64) 8] = _
  rw [spill_data entry,entry.abi.1,BitVec.add_zero]

theorem SuccessExit.data {ops} {t out : Cpu} (entry : Entry p calls g auth l f i text s)
    (run : SuccessExit p calls f s t ops out) : localData ops = returnOperands f := by
  rw [run.trace]
  let u := (successZero t).setRip (sitePC s.rip 147)
  exact restore_data s u entry.ptr entry.arch

theorem rejection_data (entry : Entry p calls g auth l f i text s) :
    localData (rejectionOps s (checkedState l s i) (l.statusChoice i)) = returnOperands f := by
  unfold rejectionOps
  split
  · exact restore_data s (invalidStatus (checkedState l s i)) entry.ptr entry.arch
  · exact restore_data s (checkedState l s i) entry.ptr entry.arch

theorem spill_safe (w : Workspace l f i text) (arch : f.isa = .x86_64) :
    Touch.Covered l f text (spillOperands f) := by
  have fits (n : Nat) (h : n + 8 ≤ 3976) : n + 8 ≤ f.depth + f.linkSize := by
    rw [Frame.depth,Frame.linkSize,arch]
    exact h
  exact .cons (.stack (off := 3960) (n := 8) w (fits 3960 (by decide)))
    (.cons (.stack (off := 3952) (n := 8) w (fits 3952 (by decide)))
    (.cons (.stack (off := 3944) (n := 8) w (fits 3944 (by decide)))
    (.cons (.stack (off := 3936) (n := 8) w (fits 3936 (by decide)))
    (.cons (.stack (off := 3928) (n := 8) w (fits 3928 (by decide)))
    (.cons (.stack (off := 3920) (n := 8) w (fits 3920 (by decide)))
    .nil)))))

theorem return_safe (w : Workspace l f i text) (arch : f.isa = .x86_64) :
    Touch.Covered l f text (returnOperands f) := by
  have fits (n : Nat) (h : n + 8 ≤ 3976) : n + 8 ≤ f.depth + f.linkSize := by
    rw [Frame.depth,Frame.linkSize,arch]
    exact h
  exact .cons (.stack (off := 3920) (n := 8) w (fits 3920 (by decide)))
    (.cons (.stack (off := 3928) (n := 8) w (fits 3928 (by decide)))
    (.cons (.stack (off := 3936) (n := 8) w (fits 3936 (by decide)))
    (.cons (.stack (off := 3944) (n := 8) w (fits 3944 (by decide)))
    (.cons (.stack (off := 3952) (n := 8) w (fits 3952 (by decide)))
    (.cons (.stack (off := 3960) (n := 8) w (fits 3960 (by decide)))
    (.cons (.stack (off := 3968) (n := 8) w (fits 3968 (by decide)))
    .nil))))))

end Discv5.PacketEncode.X86_64
