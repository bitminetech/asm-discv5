import ImportedProofs.Discv5Reply.RISCV64Shape

noncomputable section

namespace Discv5.Reply.RISCV64
open SendMessage (Layout Input Word)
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

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}

open Copy.ARM64 (readBytes)

theorem bytes_view (p : Placement) (s : Machine) (q : Address) (n : Nat) :
    Copy.RISCV64.inputBytes (MsgFinish.RISCV64.layout p) s n q = readBytes (ramView p s) q n := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    rw [Copy.RISCV64.inputBytes,readBytes,ih]
    rfl

theorem encoded {xs} (h : Args l r s) (g : Space l i r code)
    (input : readBytes (ramView p s) (payload l).base r.payload.length = r.payload)
    (entry : MsgFinish.RISCV64.Entry p s (childPC base .finishMessage)) (run : MsgFinish.RISCV64.Completed (childPC base .finishMessage) s t xs) :
    Crypto.HMACSHA256.EncodedByteList (ramView p t) l.plaintext.base ⟨1304,l.messageOffset,i.plaintext⟩ := by
  rw [g.offset]
  have result := links.finish.reference p s (childPC base .finishMessage) t xs entry run
  change Copy.RISCV64.inputBytes (MsgFinish.RISCV64.layout p) t (MsgFinish.RISCV64.output s).size (MsgFinish.RISCV64.destination s) =
    MsgFinish.RISCV64.encoded p s at result
  rw [MsgFinish.RISCV64.encoded,MsgFinish.RISCV64.payload,bytes_view,bytes_view,h.src,h.dst,h.kind,h.length,g.count,input] at result
  exact descriptor g.content result

end Discv5.Reply.RISCV64
