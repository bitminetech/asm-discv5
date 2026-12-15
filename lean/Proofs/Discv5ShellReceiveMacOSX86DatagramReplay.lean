import Proofs.Discv5ShellReceiveMacOSX86DatagramExit

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Bucket.X86_64 (spillAddress spillRegister continuation)
open Discv5.ShellReceive.X86_64.Linux (popInstruction popState)
open Discv5.Action.X86_64 (Access)

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

open Discv5.ShellEndpoint.X86_64 (Entry Completed EventGranted Frame readEndpoint)
open Discv5.ShellEndpoint (reference)
open Discv5.ShellReceive (Datagram ReceiveRequest packetCapacity)
open Discv5.ShellClose.X86_64.MacOS (ripJump)
open Discv5.Zero.X86_64 (Grants)

open Discv5.ShellReceive (received eventCapacity)
open Discv5.ShellReceive.X86_64.Linux (EventImage idle_header_image)

def stubTrace (u : Cpu) (i : Discv5.ShellReceive.MacOS.Imports.Image UInt8) :=
  [observe u (ripJump (i.pointerSlot - (i.trampoline + 6)))]

/-- The primitive steps after recvfrom include either the errno import or
    a completed call of the independently checked endpoint implementation. -/
inductive ReceiveTail (s : Cpu) (exports : String → Val) (process : ProcessView)
    (lookup : NativeVolatile) (r : Cpu) : List Access → Cpu → Prop where
  | lookupError {v t : Cpu} {first last : List Access}
      (front : Segment s.rip (continuation s) r first (beforeErrnoStub v))
      (stub : ImportedExec s.rip errnoImport (beforeErrnoStub v)
        (stubTrace (beforeErrnoStub v) errnoImport) (atErrno exports v))
      (symbol : (atErrno exports v).rip = exports "___error")
      (tail : Segment s.rip (continuation s) (completedErrno exports process v lookup) last t) :
      ReceiveTail s exports process lookup r
        (first ++ stubTrace (beforeErrnoStub v) errnoImport ++ last) t
  | endpoint {child t out : Cpu} {first suffix last : List Access}
      (front : Segment s.rip (continuation s) r first child)
      {g : Grants}
      (entry : Entry .macos g child)
      (target : child.rip = LocalCall.target s.rip .endpoint)
      (link : Discv5.ShellEndpoint.X86_64.continuation child = LocalCall.link s.rip .endpoint)
      (access : ∀ obs ∈ suffix, EventGranted .macos g child obs)
      (body : Completed .macos (LocalCall.target s.rip .endpoint) (LocalCall.link s.rip .endpoint)
        child suffix t)
      (tail : Segment s.rip (continuation s) t last out) :
      ReceiveTail s exports process lookup r (first ++ suffix ++ last) out

def DatagramReplay (s u : Cpu) (exports : String → Val) (process : ProcessView)
    (volatile lookup : NativeVolatile) {req : ReceiveRequest} (reply : NativeReceive req)
    (trace : List Access) (out : Cpu) : Prop :=
  let v := datagramCall u
  let stub := beforeReceiveStub v
  let api := atReceive exports v
  let r := completedReceive exports process v volatile reply
  ∃ first last,
    Segment s.rip (continuation s) u first stub ∧
    ImportedExec s.rip receiveImport stub (stubTrace stub receiveImport) api ∧
    api.rip = exports "_recvfrom" ∧ ReceiveArguments s u api req ∧
    ReceiveTail s exports process lookup r last out ∧
    trace = first ++ stubTrace stub receiveImport ++ last

structure DatagramGrants (s u : Cpu) : Prop where
  forward : u.flags.df = false
  child : canonical (LocalCall.target s.rip .endpoint) = true
  unsupported : canonical (s.rip + 874) = true
  jump : canonical (s.rip + 896) = true
  fields : EndpointSeparate s s.regs.rdx
  header : Excludes s (HeaderApart s.regs.rdx)
  packet : Excludes s (PacketApart s.regs.rdx)
  padding : ∀ len : Val, len ≤ 1280 → Excludes s (fun a =>
    ApartBytes (s.regs.rdx + (len + 56)) a (padCount len))
  data : PayloadLoans u
  room : s.regs.rdx.toNat + eventCapacity ≤ 2^64

theorem datagram_replay {s u : Cpu} {exports : String → Val} {process : ProcessView}
    {req : ReceiveRequest} (e : DatagramEntry s u process exports req) (grant : DatagramGrants s u)
    (volatile lookup : NativeVolatile) (reply : NativeReceive req)
    (sender : SenderReceipt (atReceive exports (datagramCall u)) reply)
    (g : Grants) (endpoint : ∀ packet, reply.reply = .transferred packet →
      Entry .macos g (senderChild (completedReceive exports process (datagramCall u) volatile reply))) :
    ∃ trace out, DatagramReplay s u exports process volatile lookup reply trace out ∧
      trace.length ≤ 73 ∧ Restored s out ∧ EventImage s out (received .macos req reply.reply) := by
  obtain ⟨prefixTrace, setup, n, pc, live, stack, event, df, loans, args, ptr, source, size⟩ :=
    receive_arguments_at_entry e
  let v := datagramCall u
  cases result : reply.reply with
  | oversized packet =>
    have valid := reply.accepted
    rw [result] at valid
    exact False.elim (by have h : Discv5.ShellSockaddr.SockaddrABI.macos = .windows := valid.1; cases h)
  | failed errno writes =>
    obtain ⟨middle, tail, call, enter, target, front, stub, name, final, k, m, restored,
        expected, _, mem⟩ := receive_failed_exit loans live pc volatile lookup reply result
    have after := ReceiveTail.lookupError front stub name final
    refine ⟨_, _, ⟨_, _, setup.append call, enter, target, args, after, rfl⟩, ?_, restored, ?_⟩
    · simp only [List.length_append, stubTrace, List.length_singleton, k, n, m]; decide
    · rw [← result, expected]
      rw [event] at mem
      have code : errno.toBitVec.zeroExtend 64 = (UInt64.ofNat errno.toNat).toBitVec := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_setWidth]
      rw [code] at mem
      exact idle_header_image s _ _ _ mem
  | transferred packet =>
    have grant' : DeliveryLoans s v process exports :=
      ⟨loans, df.trans grant.forward, source, grant.child, grant.unsupported, grant.jump,
       by rw [show v.regs.r12 = _ from event]; exact grant.fields,
       by rw [show v.regs.r12 = _ from event]; exact grant.header,
       by rw [show v.regs.r12 = _ from event]; exact grant.packet,
       by rw [show v.regs.r12 = _ from event]; exact grant.padding⟩
    obtain ⟨front, suffix, tail, t, out, call, enter, target, before, k, childPC, childRet, body, access, bound, final,
        m, restored, frame, status, address, length, base, memory⟩ :=
      receive_transferred_exit grant' live pc volatile reply packet result sender e.size g (endpoint packet result)
    have data : PayloadLoans v := by
      intro i hi
      have apart := grant.data i hi
      rw [e.event] at apart
      rw [show v.regs.r12 = _ from event]
      constructor <;> rw [show v.regs.rsp = _ from stack]
      · exact apart.sender
      · exact apart.length
      · exact apart.link
    have written := transfer_readback grant' live pc volatile reply packet result e.size event ptr size
      data (by rw [show v.regs.r12 = _ from event]; exact grant.room) frame status address length base memory
    rw [result] at written
    refine ⟨_, out, ⟨_, _, setup.append call, enter, target, args, .endpoint before
        (endpoint packet result) childPC childRet access body final, rfl⟩,
      ?_, restored, written⟩
    simp only [List.length_append, stubTrace, List.length_singleton, k, n]
    omega

end Discv5.ShellReceive.MacOS.X86_64
