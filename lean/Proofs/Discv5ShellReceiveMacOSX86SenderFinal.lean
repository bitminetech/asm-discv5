import Proofs.Discv5ShellReceiveMacOSX86SenderExitLoans

namespace Discv5.ShellReceive.MacOS.X86_64

variable {watch : BitVec 64 → Prop}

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


open Discv5.ShellReceive (ReceiveRequest received Datagram packetCapacity eventCapacity)
open Discv5.ShellEndpoint (reference)
open Discv5.ShellEndpoint.X86_64 (readEndpoint)
open Discv5.ShellReceive.X86_64.Linux (EventImage PayloadBytes)
open Discv5.Zero.X86_64 (Grants)
variable {req : ReceiveRequest}

theorem sender_data {a : Val} {o : Access} (seen : SenderAccess s v o)
    (space : ApartBytes v.regs.r12 a 56)
    (tail : ∀ i < eventCapacity, 56 + v.regs.r14.toNat ≤ i →
      v.regs.r12 + BitVec.ofNat 64 i ≠ a)
    (frame : ∀ i ≤ 6, WordApart (Discv5.Bucket.X86_64.spillAddress s i) a)
    (live : v.ms = none) : DataApart a o := by
  rcases seen with (head|pad|⟨w,pc,stack,active,exit⟩)|idle
  · obtain ⟨rd,wr⟩ := head
    refine ⟨?_,?_⟩
    · intro _ _ eq; rw [rd] at eq; contradiction
    intro _ _ eq
    rw [eq] at wr
    rcases wr with nil|length|size|kind
    · contradiction
    · cases length; exact part_frame space 48 8 (by decide)
    · cases size; exact fun j hj => space j (by omega)
    · cases kind; exact part_frame space 8 8 (by decide)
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
    exact (tail j hj past).symm
  · exact return_data frame pc stack active o exit
  · have header : HeaderApart (senderOutput s v).regs.r12 a :=
      ⟨fun j hj => space j (by omega),
        part_frame space 8 8 (by decide),part_frame space 16 8 (by decide)⟩
    exact idle_data header live o idle

theorem sender_final (h : LoadedAt s u exports l) (area : LoadArea watch s p) (output : ReceiveArea watch s p)
    (idle : IdleArea watch s) (loans : OutputLoans s u) (next : u.rip = LocalCall.link s.rip .endpoint)
    (live : u.ms = none)
    (reply : NativeReceive req) (tailSpace : TailClear watch s.regs.rdx reply.value.toNat)
    (packet : Datagram) (transfer : reply.reply = .transferred packet)
    (capacity : req.capacity = packetCapacity)
    (status : u.regs.rax = (reference packet.sender).1)
    (address : readEndpoint u.mem (s.regs.rdx+16) = (reference packet.sender).2)
    (length : u.regs.r14 = reply.value) (event : u.regs.r12 = s.regs.rdx)
    (copy : PayloadBytes u.mem s.regs.rdx (packet.bytes.take req.capacity)) :
    ∃ xs out, xs.length ≤ 30 ∧ Segment s.rip (continuation s) (changeBytes l.writes u) xs out ∧
      (∀ o ∈ xs, SafeAccess watch o) ∧ Restored s out ∧ EventImage s out (received .macos req reply.reply) := by
  let v := changeBytes l.writes u
  obtain ⟨pc,regs,active,_⟩ := exit_fields u l.writes
  have len : v.regs.r14 = reply.value := by unfold v;rw [regs,length]
  have fit : v.regs.r14 ≤ 1280 := len ▸ (transferred_fits reply packet transfer capacity).1
  obtain ⟨xs,out,run,n,safe,back,mem⟩ := sender_finished (u := v) (h.exit_loans area idle loans)
    (pc.trans next) (active.trans live) fit
  have bound : (packet.bytes.take req.capacity).length ≤ packetCapacity := by
    rw [List.length_take,capacity];exact Nat.min_le_left ..
  refine ⟨xs,out,n,run,?_,back,?_⟩
  · intro o m a ha
    refine ⟨run.fetch_apart (area.guardCode _ ha) o m,?_⟩
    apply sender_data (safe o m) _ _ (idle.spills a (.inr ha)) (active.trans live)
    · rw [regs,event];exact output.data.header a ha
    · rw [regs,event,length];exact tailSpace a ha
  exact sender_image (t := changeBytes l.writes u) reply packet transfer capacity
    (by rw [regs,status]) ((h.sender output).trans address) len (by rw [regs,event])
    (h.payload output bound copy) mem

end Timer

end Discv5.ShellReceive.MacOS.X86_64
