import ImportedProofs.Discv5OnHandshake.RISCV64Refresh

namespace Discv5.OnHandshake.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open OnMessagePacket (Intact resumeSP PacketData)

open OnMessagePacket (marker challengeSlot)

open RequestDispatch (Chain)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (TranslatedMemory)
open Crypto.RISCV64 (CPU)

open PacketEncode.RISCV64 (ramView)
open OnMessagePacket.RISCV64 (Projection)

variable {p : Placement} {linked : LinkedImage} {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : Machine} {i : Input} {c : Driver p linked l code d b initial}


variable {q : Pointers} {j : Nat} {src : Source} {k : SessionKeys}

def sourceFlag : Source → Word
  | .cached _ => 0
  | .supplied _ => 1

theorem complete_route (env : Boundary c i)
    (x : Progress c i (.native (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).route :: (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).deliver src) s)
    (pos : Positioned (MessageDecrypt.RISCV64.handshakeAddress linked) l q 113 s)
    (work : q.work = l.scratch.base)
    (flag : q.flag = sourceFlag src)
    (accepted : Committed l d i j src k (ramView p s))
    (effect : Prepared l i j k (ramView p initial) (ramView p s)) :
    Done c i (.native (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).route :: (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).deliver src) s (Result c i) := by
  obtain ⟨path,afterBranch,memory,kept⟩ :=
    pos.cached (env.host.platform.region _ x.visit) pos.ctx.flag
  obtain ⟨next,same⟩ := x.localStep path memory kept
  have ready := same.symm ▸ accepted
  have updated := same.symm ▸ effect
  refine Block.prepend (more := (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).deliver src) (native_segment path (.same memory kept)) ?_
  have targetEq := (route_branch q.flag).trans (congrArg (fun v : Word => if v = 0 then 120 else 114) flag)
  rw [targetEq] at afterBranch
  cases src with
  | cached n =>
    exact complete_dispatch env (q := q) (j := j) (src := .cached n) (k := k)
      ⟨next,afterBranch.pc,afterBranch.sp,afterBranch.ctx⟩ work ready.decision ready.delivery updated
  | supplied row =>
    exact complete_add env (q := q) (j := j) (row := row) (k := k)
      ⟨next,afterBranch.pc,afterBranch.sp,afterBranch.ctx⟩ work ready updated

end Discv5.OnHandshake.RISCV64
