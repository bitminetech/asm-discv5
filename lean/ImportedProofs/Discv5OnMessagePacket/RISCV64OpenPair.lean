import ImportedProofs.Discv5OnMessagePacket.RISCV64Limits
import ImportedProofs.Discv5OnMessagePacket.Visible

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

variable {other s' t' : Machine} {d' : SendMessage.Input} {b' : HandleMessage.Directory}
  {c' : Driver p linked l code d' b' other} {j : Input} {k : Nat} {e f : Event}

structure Deployment (c : Driver p linked l code d b initial)
    (c' : Driver p linked l code d' b' other) : Prop where
  offset : c.offset = c'.offset
  mintLayout : c.mintLayout = c'.mintLayout
  mintRAM : c.mintRAM = c'.mintRAM
  mintCopy : c.mintCopy = c'.mintCopy
  mintStore : c.mintStore = c'.mintStore
  sender : c.sender = c'.sender

def OpenTrace : Event → Event → Prop
  | .decrypt xs, .decrypt ys => xs = ys
  | _, _ => False

theorem open_pair (a : Boundary c i) (b : Boundary c' j)
    (link : Deployment c c') (same : Visible i j) (hit : session i = some k)
    (left : Audit c i (.decrypt k) s e t) (right : Audit c' j (.decrypt k) s' f t') :
    OpenTrace e f := by
  cases left with
  | decrypt call proj entry path _ _ =>
  cases right with
  | decrypt call' proj' entry' path' _ _ =>
    have dec := Classical.choice a.decoded
    have dec' := Classical.choice b.decoded
    obtain ⟨h,key,src,dst⟩ := logical_args hit call.args.2.1 proj.native
    obtain ⟨h',key',src',dst'⟩ :=
      logical_args (same.found.symm.trans hit) call'.args.2.1 proj'.native
    have header := dec.bounds.1.trans dec'.bounds.1.symm
    have sp := (proj.regs call).2.1.trans (proj'.regs call').2.1.symm
    have len : (MessageDecrypt.sealed i.packet i.header).size =
        (MessageDecrypt.sealed j.packet j.header).size := by
      rw [dec.suffix.1,dec'.suffix.1,same.length]
    have comparable : MessageDecrypt.RISCV64.PublicInput (c.openCPU s) (c'.openCPU s')
        (packetList i c.offset) (packetList j c'.offset) i.header j.header
        (i.readKey k) (j.readKey k) 1304 := by
      refine ⟨sp,h.trans h'.symm,key.trans key'.symm,src.trans src'.symm,dst.trans dst'.symm,
        link.offset,header,?_,?_⟩
      · simp only [packetList]
        exact len
      · simp only [packetList]
        exact same.status dec dec' hit
    exact MessageDecrypt.RISCV64.whole_observations_public comparable
      entry.caller entry'.caller path path'

end Discv5.OnMessagePacket.RISCV64
