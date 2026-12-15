import Proofs.Discv5ShellReceiveMacOSArm64SenderExitLoans

namespace Discv5.ShellReceive.MacOS.ARM64

variable {watch : BitVec 64 → Prop}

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


open Discv5.ShellReceive (received Datagram packetCapacity eventCapacity senderCapacity)
open Discv5.ShellEndpoint (reference)
open Discv5.ShellEndpoint.ARM64 (readEndpoint)
open Discv5.ShellNow.ARM64.System (Loaded)
variable {req : ReceiveRequest}

theorem sender_restored {v : State} (h : LoadedAt c t l) (area : LoadArea watch c)
    (distinct : SavedApart s c.process) (stack : s.sp = c.sp)
    (dest : t.readReg64 (.gpr 21) = s.readReg64 (.gpr 21))
    (sp : t.sp = s.sp) (v_eq : v = changeBytes l.writes t)
    (fit : (v.readReg64 (.gpr 22)).toNat ≤ packetCapacity)
    (saved : ∀ i < 64, t.mem.cells (s.sp + BitVec.ofNat 64 i) = s.mem.cells (s.sp + BitVec.ofNat 64 i))
    (returned : (emittedOutput v).status = .Running)
    (paddedSP : (if v.readReg64 .x0 = 0 then idleWritten (senderOutput v)
      else packetPadded (senderOutput v)).sp = v.sp)
    (memory : (emittedOutput v).mem = senderMemory v) :
    Reloaded s (emittedOutput v) := by
  subst v
  obtain ⟨_,stackV,_,regs⟩ := exit_fields t l.writes
  let v := changeBytes l.writes t
  let u := if v.readReg64 .x0 = 0 then idleWritten (senderOutput v) else packetPadded (senderOutput v)
  have same : u.sp = s.sp := paddedSP.trans (stackV.trans sp)
  apply reloaded_of_spills (s := s) (t := u) returned same
  intro off small
  change u.mem = _ at memory
  rw [memory]
  apply same_word
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have free := distinct.event (off+j) (by omega)
  refine (sender_outside (t := changeBytes l.writes t) (by rw [regs,dest];exact free) fit).trans ?_
  refine Eq.trans (h.support.outside _ ?_) (saved (off+j) (by omega))
  intro m
  have frame := (area.data _ (.inl m)).1
  rw [← stack] at frame
  exact frame (off+j) (by omega) rfl

theorem sender_saved {base : Address} {s t r : State} {req : ReceiveRequest}
    {process : ProcessView} (distinct : SavedApart s process)
    (reply : NativeReceive req) (packet : Datagram) (transfer : reply.reply = .transferred packet)
    (size : req.capacity = packetCapacity) (pc : r.pc = sitePC base receiveSignSlot.val)
    (dest : r.readReg64 (.gpr 21) = s.readReg64 (.gpr 21))
    (native : r.mem = (receiveReturn process (datagramState s 8) reply).memory)
    (frame : Discv5.ShellEndpoint.ARM64.Frame (senderChild base r) t) :
    ∀ i < 64, t.mem.cells (s.sp + BitVec.ofNat 64 i) = s.mem.cells (s.sp + BitVec.ofNat 64 i) := by
  intro i hi
  have free := distinct.event i hi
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

end Timer

end Discv5.ShellReceive.MacOS.ARM64
