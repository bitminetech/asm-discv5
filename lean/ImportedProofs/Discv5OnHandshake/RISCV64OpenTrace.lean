import ImportedProofs.Discv5OnHandshake.SignedAt
import ImportedProofs.Discv5OnHandshake.RISCV64Comparability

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

variable {other s' t' : Machine} {d' : SendMessage.Input} {b' : HandleMessage.Directory}
  {c' : Driver p linked l code d' b' other} {j : Input} {e f : Event}

def OpenTrace : Event → Event → Prop
  | .decrypt xs, .decrypt ys => xs = ys
  | _, _ => False

theorem open_trace (a : Boundary c i) (b : Boundary c' j)
    (comparison : Comparable c c' i j) (seen : Both c c' i j (.child .openMessage) s s')
    (left : Audit c i (.child .openMessage) s e t) (right : Audit c' j (.child .openMessage) s' f t') :
    OpenTrace e f := by
  cases left with
  | @decrypt _ _ _ x _ call work leftKey proj entry path _ _ =>
  cases right with
  | @decrypt _ _ _ y _ call' work' rightKey proj' entry' path' _ _ =>
    have same := comparison.visible
    have link := comparison.deployment
    have dec := Classical.choice a.decoded
    have dec' := Classical.choice b.decoded
    obtain ⟨h,key,src,dst⟩ := logical_args work call.args.2 proj.native
    obtain ⟨h',key',src',dst'⟩ :=
      logical_args work' call'.args.2 proj'.native
    have header := congrArg ByteArray.size same.header
    have sp := (projected_regs proj call).2.1.trans (projected_regs proj' call').2.1.symm
    have len : (MessageDecrypt.sealed i.packet i.header).size =
        (MessageDecrypt.sealed j.packet j.header).size := by
      rw [dec.suffix.1,dec'.suffix.1,same.length,same.record dec dec']
    have comparable : MessageDecrypt.RISCV64.PublicInput (c.openCPU s) (c'.openCPU s')
        (packetList i c.offset) (packetList j c'.offset) i.header j.header
        (readKey x) (readKey y) 1304 := by
      refine ⟨sp,h.trans h'.symm,key.trans key'.symm,src.trans src'.symm,dst.trans dst'.symm,
        link.offset,header,?_,?_⟩
      · simp only [packetList]
        exact len
      · simp only [packetList]
        exact same.opened_status dec dec' seen.member leftKey rightKey
    exact MessageDecrypt.RISCV64.whole_observations_public comparable
      entry.caller entry'.caller path path'

end Discv5.OnHandshake.RISCV64
