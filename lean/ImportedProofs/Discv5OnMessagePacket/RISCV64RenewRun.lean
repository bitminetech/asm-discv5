import ImportedProofs.Discv5OnMessagePacket.RISCV64Refresh
import ImportedProofs.Discv5OnMessagePacket.Renew
import ImportedProofs.Discv5SendMessage.RISCV64Writes

namespace Discv5.OnMessagePacket.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000
open Discv5.Bucket.RISCV64 (OrdinaryWordWrite patchWord word_regs)

open SendMessage (Layout)
open PacketEncode.RISCV64 (ramView view_word)
open SendMessage.RISCV64 (Mapping)

theorem refresh_packet {p : Placement} {base stop : Address} {s : Machine} {l : Layout} {d : SendMessage.Input}
    {i : Input} {j : Nat} (v : l.Valid d) (hit : session i = some j)
    (time : d.now = i.now) (before : Reply.Before (ramView p s) l d)
    (region : ∀ t, Kept s t → t.mem = s.mem → Ready p t base stop)
    (pc : s.regs.get? .PC = some (sitePC base 32))
    (ctx : Context l.scratch.base s) (stored : s.regs.get? .x19 = some (l.slot j).base)
    (mapping : Mapping p (Retained l) ((l.slot j).base+64))
    (read : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (l.scratch.base+24))
    (write : ∀ t, Kept s t → t.mem = s.mem →
      OrdinaryWordWrite t ((l.slot j).base+64) (p.physical ((l.slot j).base+64)))
    (aligned : ((l.slot j).base+64).toNat % 8 = 0) :
    let t := updateStamp p base (l.slot j).base i.now s
    BodyReplay base stop s (updateEvents base l.scratch.base (l.slot j).base) t ∧
    t.regs.get? .PC = some (sitePC base (entrySite .dispatch)) ∧ Context l.scratch.base t ∧
    Stamped l d j (ramView p s) (ramView p t) ∧
    t.regs.get? .x2 = s.regs.get? .x2 := by
  have clock := before.now.trans time
  rw [view_word] at clock
  obtain ⟨path,next,context,write,ptr⟩ :=
    update_stamp region pc ctx stored clock read write aligned
  refine ⟨path,next,context,stamped v (session_bound hit) ?_,ptr⟩
  rw [time]
  exact SendMessage.RISCV64.word_effect p s _ _ mapping

end Discv5.OnMessagePacket.RISCV64
