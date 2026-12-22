import ImportedProofs.Discv5OnMessagePacket.RISCV64Handler

namespace Discv5.OnMessagePacket.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open PacketEncode (SameBytes)
open PacketEncode.RISCV64 (ramView)
open RequestDispatch (Chain)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (TranslatedMemory)
open Crypto.RISCV64 (CPU)
open PacketEncode.RISCV64 (ramView)
open PacketEncode.RISCV64 (fixedRegs)


variable {p : Placement} {linked : LinkedImage} {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : Machine} {i : Input} {c : Driver p linked l code d b initial}

theorem complete_auth (env : Boundary c i) {j : Nat}
    (hit : session i = some j) (ok : authenticated i j)
    (start : Progress c i ((route linked l initial).dispatch j) s)
    (pc : s.regs.get? .PC = some (sitePC (MessageDecrypt.RISCV64.callerAddress linked) 32)) (ptr : s.regs.get? .x2 = some (resumeSP l))
    (ctx : Context l.scratch.base s) (stored : s.regs.get? .x19 = some (l.slot j).base)
    (prior : Reply.Stable l (ramView p initial) (ramView p s))
    (input : HandleMessage.Incoming l (ramView p s) (plaintext i j) 24) :
    Done c i ((route linked l initial).dispatch j) s (Result c i) := by
  obtain ⟨mapping,read,write,aligned⟩ := env.host.stamp s j start.visit hit pc
  obtain ⟨path,next,context,change,stack⟩ := refresh_packet env.valid hit env.clock
    (prior.before env.valid env.ingress.outbound) (env.host.platform.region s start.visit)
    pc ctx stored mapping read write aligned
  have seg := native_segment (c := c) (i := i) path
    (.store ((l.slot j).base + 64#64) (i.now + 1) (by
      apply kept_put _ .PC _ rfl
      refine ⟨?_,rfl,rfl,rfl,rfl⟩
      intro r hr
      rw [Bucket.RISCV64.word_regs]
      exact (kept_put (advance_kept (advance_kept (.refl _) _ .x5 _ rfl) _ .x5 _ rfl) .nextPC _ rfl).registers r hr)
      (by exact ⟨_,List.Mem.tail _ (List.Mem.tail _ (.head _)),rfl⟩) rfl)
  have ready := Progress.advance (more := [.native ((route linked l initial).call .dispatch),
    .dispatch j,.native (route linked l initial).joinHandler,.native (route linked l initial).leave])
    start seg change.saved (stamp_fixed p _ _)
  have data := arrival env.valid env.reply env.clock env.ingress.outbound prior hit ok input change
  exact seg.prepend (complete_handle env (dispatch_path (Classical.choice env.decoded) hit ok).1
    ⟨ready,next,stack.trans ptr,context⟩ data)

end Discv5.OnMessagePacket.RISCV64
