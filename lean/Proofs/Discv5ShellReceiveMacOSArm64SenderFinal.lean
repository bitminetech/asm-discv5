import Proofs.Discv5ShellReceiveMacOSArm64SenderSaved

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

theorem sender_data {a : Address} {o : Observation} (seen : SenderAccess t o)
    (space : Apart a (t.readReg64 (.gpr 21)) 56)
    (tail : ∀ i < eventCapacity, 56 + (t.readReg64 (.gpr 22)).toNat ≤ i →
      t.readReg64 (.gpr 21) + BitVec.ofNat 64 i ≠ a)
    (frame : Apart a t.sp 272) : DataApart a o := by
  rcases seen with (head|pad|⟨v,stack,exit⟩)|idle
  · obtain ⟨rd,wr⟩ := head
    refine ⟨?_,?_⟩
    · intro _ _ eq; rw [rd] at eq; contradiction
    intro _ _ eq
    rw [eq] at wr
    rcases wr with nil|length|size|kind
    · contradiction
    · cases length; exact space.subspan 48 8 (by decide)
    · cases size; exact fun j hj => space j (by omega)
    · cases kind; exact space.subspan 8 8 (by decide)
  · obtain ⟨rd,wr⟩ := pad
    refine ⟨?_,?_⟩
    · intro _ _ eq; rw [rd] at eq; contradiction
    intro _ _ eq
    rw [eq] at wr
    rcases wr with nil|⟨j,hj,past,pos⟩
    · contradiction
    cases pos
    intro i hi
    have zero : i = 0 := by omega
    subst i
    rw [BitVec.add_zero]
    exact tail j hj past
  · exact return_data (s := v) (by rw [stack];exact frame) o exit
  · have unchanged : (senderOutput t).readReg64 (.gpr 21) = t.readReg64 (.gpr 21) :=
      (endpoint_status_not_clobbered Linked.base t).1
    apply idle_data _ o idle
    rw [unchanged]
    exact fun j hj => space j (by omega)

theorem sender_final (h : LoadedAt c t l) (area : LoadArea watch c) (output : ReceiveArea watch c)
    (distinct : SavedApart s c.process) (stack : s.sp = c.sp)
    (dest : t.readReg64 (.gpr 21) = c.event) (event : s.readReg64 (.gpr 21) = c.event)
    (sp : t.sp = s.sp)
    (saved : ∀ i < 64, t.mem.cells (s.sp + BitVec.ofNat 64 i) = s.mem.cells (s.sp + BitVec.ofNat 64 i))
    (image : Loaded Linked.words c.base t.mem) (away : ∀ i : Slot, sitePC c.base i.val ≠ c.stop)
    (loans : OutputLoans c.base t) (next : t.pc = LocalCall.endpoint.link c.base)
    (live : t.status = .Running)
    (reply : NativeReceive req) (tailSpace : TailClear watch c.event reply.value.toNat)
    (packet : Datagram) (transfer : reply.reply = .transferred packet)
    (capacity : req.capacity = packetCapacity)
    (status : t.readReg64 .x0 = (reference packet.sender).1)
    (address : readEndpoint t.mem (c.event+16) = (reference packet.sender).2)
    (length : t.readReg64 (.gpr 22) = reply.value)
    (copy : PayloadBytes t.mem c.event (packet.bytes.take req.capacity)) :
    ∃ xs out, xs.length ≤ 47 ∧ Segment c.base c.stop (changeBytes l.writes t) xs out ∧
      (∀ o ∈ xs, SafeAccess watch o) ∧ Reloaded s out ∧ EventImage out.mem c.event (received .macos req reply.reply) := by
  let v := changeBytes l.writes t
  obtain ⟨pc,pos,active,regs⟩ := exit_fields t l.writes
  have len : v.readReg64 (.gpr 22) = reply.value := (regs _).trans length
  have fit : (v.readReg64 (.gpr 22)).toNat ≤ packetCapacity := by
    rw [len,X86_64.NativeReceive.value,transfer,capacity]
    change min 1280 packet.bytes.length % 2^64 ≤ 1280
    have := Nat.min_le_left 1280 packet.bytes.length
    omega
  obtain ⟨xs,n,safe,run,_,returned,padded,mem⟩ :=
    sender_finished (s := v) (h.exit_image area image) (active.trans live) (pc.trans next)
      (fun i => away (senderStatusSlot i)) (fun i => away (idleSlot i))
      (fun i => away (packetSlot i)) (fun i => away (padSlot i))
      (fun i => away (returnSlot i)) (h.exit_loans area (sp.trans stack) loans) fit
  have back := sender_restored h area distinct stack (dest.trans event.symm) sp rfl fit saved
    returned padded mem
  have ep : v.readReg64 (.gpr 21) = c.event := (regs _).trans dest
  refine ⟨xs,_,n,run,?_,back,?_⟩
  · intro o m a ha
    obtain ⟨i,loc⟩ := run.fetch_sites o m
    refine ⟨by rw [loc];exact area.guardCode _ ha i,?_⟩
    apply sender_data (safe o m)
    · rw [show (changeBytes l.writes t).readReg64 (.gpr 21) = _ from ep]
      exact output.data.header a ha
    · change ∀ i < eventCapacity, 56 + (v.readReg64 (.gpr 22)).toNat ≤ i →
        v.readReg64 (.gpr 21) + BitVec.ofNat 64 i ≠ a
      rw [ep,len]
      exact tailSpace a ha
    · rw [pos,sp,stack];exact (area.data a (.inr ha)).1
  have bound : (packet.bytes.take req.capacity).length ≤ packetCapacity := by
    rw [List.length_take,capacity];exact Nat.min_le_left ..
  rw [← ep]
  exact sender_image (t := v) reply packet transfer capacity ((regs _).trans status)
    (by rw [ep];exact (h.sender output).trans address) len (by rw [ep];exact h.payload output bound copy) mem

end Timer

end Discv5.ShellReceive.MacOS.ARM64
