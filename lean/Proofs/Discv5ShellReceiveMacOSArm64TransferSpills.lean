import Proofs.Discv5ShellReceiveMacOSArm64TransferReadback

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.ShellReceive (Datagram ReceiveRequest packetCapacity eventCapacity tailPadding)
open Discv5.ShellEndpoint (reference)
open Discv5.ShellEndpoint.ARM64 (Completed Granted Frame Preserved readEndpoint)

open Discv5.ShellReceive (padded_fit senderCapacity)
open Discv5.Bucket.ARM64 (write64_outside)
open Discv5.Copy.ARM64 (writeBytes_outside)

theorem sender_outside {t : State} {p : Address}
    (event : Apart p (t.readReg64 (.gpr 21)) eventCapacity)
    (fit : (t.readReg64 (.gpr 22)).toNat ≤ packetCapacity) :
    (senderMemory t).cells p = t.mem.cells p := by
  let len := t.readReg64 (.gpr 22)
  have space := padded_fit fit
  have pad : Apart p (t.readReg64 (.gpr 21) + 56 + len) (List.replicate (tailPadding len.toNat)
      (0 : BitVec 8)).length := by
    rw [List.length_replicate]
    have h := event.subspan (56 + len.toNat) (tailPadding len.toNat) space
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.ofNat_toNat] at h
    exact h
  unfold senderMemory
  dsimp only
  split
  · exact idle_outside _ _ (fun i h => event i (Nat.lt_of_lt_of_le h (by decide)))
  · refine (writeBytes_outside _ _ _ _ pad.excludes).trans ?_
    refine (write64_outside _ _ _ _ (event.subspan 8 8 (by decide)).excludes).trans ?_
    have size : Apart p (t.readReg64 (.gpr 21)) 8 :=
      fun i h => event i (Nat.lt_of_lt_of_le h (by decide))
    refine (write64_outside _ _ _ _ size.excludes).trans ?_
    exact write64_outside _ _ _ _ (event.subspan 48 8 (by decide)).excludes

theorem transfer_outside {req : ReceiveRequest} (s : State) (process : ProcessView)
    (reply : NativeReceive req) (packet : Datagram) (transfer : reply.reply = .transferred packet)
    (size : req.capacity = packetCapacity) {p : Address}
    (event : Apart p (s.readReg64 (.gpr 21)) eventCapacity)
    (sender : Apart p (s.sp + 64) senderCapacity)
    (length : Apart p (s.sp + 192) 4) :
    (receiveReturn process (datagramState s 8) reply).memory.cells p = s.mem.cells p := by
  let data := (packet.bytes.take req.capacity).map UInt8.toBitVec
  have bound : data.length ≤ packetCapacity := by
    rw [show data.length = _ from List.length_map .., List.length_take, size]
    exact Nat.min_le_left ..
  let start := s.mem.write32 (s.sp+192) 128
  let dst := s.readReg64 (.gpr 21) + 56
  let stored := start.writeBytes dst data
  have space : Apart p dst data.length := fun i hi =>
    event.subspan 56 packetCapacity (by decide) i (Nat.lt_of_lt_of_le hi bound)
  have same : stored.cells p = s.mem.cells p :=
    (writeBytes_outside start dst p data space.excludes).trans (word_outside s.mem 128 length)
  have rest := (partial_outside stored reply.senderBytes sender).trans same
  simp only [receiveReturn, transfer, ordinaryReturn, Option.elim_none]
  cases reply.returnedLength with
  | none => exact rest
  | some n => exact (word_outside (partialWrite stored (s.sp + 64) reply.senderBytes)
      n.toBitVec length).trans rest

theorem transferred_reloaded {base : Address} {s t r : State} {req : ReceiveRequest}
    {process : ProcessView} (distinct : SavedApart s process)
    (reply : NativeReceive req) (packet : Datagram) (transfer : reply.reply = .transferred packet)
    (size : req.capacity = packetCapacity) (pc : r.pc = sitePC base receiveSignSlot.val)
    (returned : (emittedOutput t).status = .Running)
    (paddedSP : (if t.readReg64 .x0 = 0 then idleWritten (senderOutput t)
      else packetPadded (senderOutput t)).sp = t.sp)
    (stack : t.sp = s.sp) (event : t.readReg64 (.gpr 21) = s.readReg64 (.gpr 21))
    (dest : r.readReg64 (.gpr 21) = s.readReg64 (.gpr 21))
    (native : r.mem = (receiveReturn process (datagramState s 8) reply).memory)
    (frame : Frame (senderChild base r) t)
    (fit : (t.readReg64 (.gpr 22)).toNat ≤ packetCapacity)
    (memory : (emittedOutput t).mem = senderMemory t) :
    Reloaded s (emittedOutput t) := by
  let begin := senderOutput t
  let u := if t.readReg64 .x0 = 0 then idleWritten begin else packetPadded begin
  have sp : u.sp = s.sp := paddedSP.trans stack
  apply reloaded_of_spills (s := s) (t := u) returned sp
  intro off small
  change u.mem = _ at memory
  rw [memory]
  apply same_word
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have free := distinct.event (off+j) (by omega)
  refine (sender_outside (t := t) (by rw [event]; exact free) fit).trans ?_
  have stable := sender_frame pc frame
  rw [dest, native] at stable
  refine (stable.1 _ (free.subspan 16 32 (by decide)).excludes).trans ?_
  refine transfer_outside s process reply packet transfer size free ?_ ?_
  all_goals
    intro k hk h
    rw [BitVec.add_assoc, BitVec.add_right_inj] at h
    have eqn := congrArg BitVec.toNat h
    simp [BitVec.toNat_add] at eqn
    unfold senderCapacity at *
    omega

end Discv5.ShellReceive.MacOS.ARM64
