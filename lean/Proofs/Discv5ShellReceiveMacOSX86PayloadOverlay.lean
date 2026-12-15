import Proofs.Discv5ShellReceiveMacOSX86DatagramArrival

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {s t u v : Cpu} {api base stop : Val} {c : ClockReply} {exports : String → Val}
    {xs ys : List Access} {actions : List Action}

open Discv5.ShellReceive.MacOS.Imports

namespace Timer

variable {pc : Nat} {op : Service} {site : Site pc op} {arg : NativeRequest}
    {abi : NativeVolatile} {r : Return} {l : Loader} {p : ProcessView}

open Discv5.ShellReceive.MacOSQueue (Queue CancelState)


open Discv5.ShellReceive (ReceiveRequest packetCapacity senderCapacity)
open Discv5.ShellReceive.X86_64.Linux (writeBytes writePartial)
variable {edits : ByteEdits} {m n : Mem}

theorem overlay_byte (mem : Binding.SameBytes (Binding.overlay edits m) n)
    (addr : Val) (b : BitVec 8) (apart : ∀ w ∈ edits, w.1 ≠ addr) :
    Binding.SameBytes (Binding.overlay edits (m.write addr b)) (n.write addr b) := by
  intro a
  by_cases atAddr : a = addr
  · subst a
    have free : (Binding.overlay edits (m.write addr b)).read addr = (m.write addr b).read addr := by
      refine ByteEdits.preserve (P := fun v : Mem => v.read addr = (m.write addr b).read addr) rfl ?_
      exact fun _ prev w h => (Discv5.ShellSend.X86_64.Linux.patch_outside _ _ _ _ (apart w h).symm).trans prev
    rw [free,Mem.read_write_same,Mem.read_write_same]
  rw [Mem.read_write_ne _ _ _ _ atAddr]
  exact (Binding.overlay_read edits (Mem.read_write_ne _ _ _ _ atAddr)).trans (mem a)

theorem overlay_partial {count : Nat} (mem : Binding.SameBytes (Binding.overlay edits m) n)
    (addr : Val) (bytes : List (Fin count × UInt8)) (apart : ∀ w ∈ edits, ApartBytes addr w.1 count) :
    Binding.SameBytes (Binding.overlay edits (writePartial m addr bytes)) (writePartial n addr bytes) := by
  induction bytes generalizing m n with
  | nil => exact mem
  | cons b bs ih => exact ih (overlay_byte mem _ _ (fun w h => apart w h _ b.1.isLt))

theorem overlay_payload (mem : Binding.SameBytes (Binding.overlay edits m) n)
    (addr : Val) (bytes : List UInt8) (k : Nat)
    (apart : ∀ w ∈ edits, ∀ j, k ≤ j → j < k+bytes.length → w.1 ≠ addr+BitVec.ofNat 64 j) :
    Binding.SameBytes (Binding.overlay edits (writeFrom m addr bytes k)) (writeFrom n addr bytes k) := by
  induction bytes generalizing m n k with
  | nil => exact mem
  | cons b bs ih =>
    simp only [List.length_cons] at apart
    exact ih (overlay_byte mem (addr+BitVec.ofNat 64 k) b.toBitVec
      (fun w h => apart w h k (by omega) (by omega))) (k+1)
      (fun w h j hj lt => apart w h j (by omega) (by omega))

end Timer

end Discv5.ShellReceive.MacOS.X86_64
