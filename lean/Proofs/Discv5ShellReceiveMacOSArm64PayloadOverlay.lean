import Proofs.Discv5ShellReceiveMacOSArm64DatagramArrival

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellSockaddr.ARM64 (observe Observation)

set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)
open Discv5.ShellReceive (ReceiveRequest)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState)

open Discv5.ShellReceive.MacOS.X86_64 (PairPollResult)
open Now (savedBase)

open Discv5.ShellNow.ARM64.System (sitePC)

namespace Timer

variable {c : Context} {s t : State} {n : Nat} {op : NativeService} {site : Service.Site n op}
    {arg : Request} {abi : ABICompletion} {r : ServiceReturn} {tr : List Observation} {l : Loader}


open Discv5.ShellReceive (packetCapacity senderCapacity)
variable {edits : ByteEdits}

theorem overlay_payload (m : Memory) (addr : Address) (bytes : List (BitVec 8))
    (apart : ∀ w ∈ edits, Apart w.1 addr bytes.length) :
    (Binding.overlay edits m).writeBytes addr bytes = Binding.overlay edits (m.writeBytes addr bytes) := by
  induction edits generalizing m with
  | nil => rfl
  | cons w ws ih =>
    change (Binding.overlay ws (m.write8 w.1 w.2)).writeBytes _ _ =
      Binding.overlay ws ((m.writeBytes addr bytes).write8 w.1 w.2)
    rw [ih _ (fun a ha => apart a (List.mem_cons_of_mem _ ha))]
    rw [Discv5.StoreBE.ARM64.writeBytes_commute_patch _ _ _ _ _
      (fun j hj => (apart w (List.mem_cons_self ..) j hj).symm)]

theorem overlay_byte (m : Memory) (addr : Address) (b : BitVec 8)
    (apart : ∀ w ∈ edits, addr ≠ w.1) :
    (Binding.overlay edits m).write8 addr b = Binding.overlay edits (m.write8 addr b) := by
  induction edits generalizing m with
  | nil => rfl
  | cons w ws ih =>
    change (Binding.overlay ws (m.write8 w.1 w.2)).write8 _ _ =
      Binding.overlay ws ((m.write8 addr b).write8 w.1 w.2)
    rw [ih _ (fun a ha => apart a (List.mem_cons_of_mem _ ha))]
    rw [Discv5.StoreBE.ARM64.write8_commute _ _ _ _ _ (apart w (List.mem_cons_self ..)).symm]

theorem overlay_partial {count : Nat} (m : Memory) (addr : Address) (bytes : List (Fin count × UInt8))
    (apart : ∀ w ∈ edits, Apart w.1 addr count) :
    partialWrite (Binding.overlay edits m) addr bytes = Binding.overlay edits (partialWrite m addr bytes) := by
  induction bytes generalizing m with
  | nil => rfl
  | cons b bs ih =>
    change partialWrite ((Binding.overlay edits m).write8 (addr+BitVec.ofNat 64 b.1.val) b.2.toBitVec)
      addr bs = Binding.overlay edits (partialWrite (m.write8 _ _) addr bs)
    rw [overlay_byte _ _ _ (fun w h => apart w h _ b.1.isLt),ih]

end Timer

end Discv5.ShellReceive.MacOS.ARM64
