import Proofs.Discv5ShellReceiveMacOSArm64TransferSpills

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

open Discv5.ShellReceive (received senderCapacity)

inductive ReceiveTail (base stop : Address) (exports : String → Address)
    (process : ProcessView) (lookup : ABICompletion) (r : State) :
    List Observation → State → Prop where
  | lookupError {v out : State} {front stub tail : List Observation}
      (call : Segment base stop r front (beforeErrnoStub base v))
      (enter : ImportedExec base (base - Linked.base) errnoImport (beforeErrnoStub base v)
        stub (atErrno base exports v))
      (name : (atErrno base exports v).pc = exports "___error")
      (ret : Segment base stop (resumedErrno base exports v lookup process) tail out) :
      ReceiveTail base stop exports process lookup r (front ++ stub ++ tail) out
  | endpoint {child t out : State} {front suffix tail : List Observation}
      (call : Segment base stop r front child)
      (grant : Discv5.ShellEndpoint.ARM64.Entry .macos child)
      (target : child.pc = LocalCall.endpoint.target base)
      (link : child.readReg64 .lr = LocalCall.endpoint.link base)
      (access : ∀ obs ∈ suffix, Granted child obs)
      (done : Completed .macos (LocalCall.endpoint.target base) (LocalCall.endpoint.link base)
        child suffix t)
      (ret : Segment base stop t tail out) :
      ReceiveTail base stop exports process lookup r (front ++ suffix ++ tail) out

def DatagramReplay (base stop : Address) (s : State) (exports : String → Address)
    (process : ProcessView) (abi lookup : ABICompletion) {req : ReceiveRequest}
    (reply : NativeReceive req) (trace : List Observation) (out : State) : Prop :=
  let v := datagramState s 8
  let api := atReceive base exports v
  let r := completedReceive base exports process v abi reply
  ∃ front stub tail, Segment base stop s front (beforeReceiveStub base v) ∧
    ImportedExec base (base - Linked.base) receiveImport (beforeReceiveStub base v) stub api ∧
    api.pc = exports "_recvfrom" ∧ request (.common .receive) api = .common (.datagram
      req.socket.descriptor.toUInt32 (s.readReg64 (.gpr 21) + 56) req.capacity 128
      (s.sp + 64) (s.sp + 192)) ∧
    api.mem.read32 (s.sp + 192) = BitVec.ofNat 32 req.addressCapacity ∧
    ReceiveTail base stop exports process lookup r tail out ∧
    trace = front ++ stub ++ tail

structure DatagramEntry (base stop : Address) (s : State) (exports : String → Address)
    (process : ProcessView) (req : ReceiveRequest) : Prop where
  loans : ReceiveLoans base stop exports process s
  output : DeliveryLoans base s
  data : PayloadApart s.sp (s.readReg64 (.gpr 21))
  saved : SavedApart s process
  live : s.status = .Running
  pc : s.pc = base + 720
  slide : (base - Linked.base) &&& 0xfff#64 = 0
  fd : receiveFD s = req.socket.descriptor.toUInt32
  size : req.capacity = packetCapacity
  addressSize : req.addressCapacity = senderCapacity

theorem datagram_replay {base stop : Address} {s : State} {exports : String → Address}
    {process : ProcessView} {req : ReceiveRequest} (e : DatagramEntry base stop s exports process req)
    (abi lookup : ABICompletion) (reply : NativeReceive req)
    (sender : SenderReceipt process (datagramState s 8) reply)
    (endpoint : ∀ packet, reply.reply = .transferred packet →
      SenderLoans base (completedReceive base exports process (datagramState s 8) abi reply)) :
    ∃ trace out, DatagramReplay base stop s exports process abi lookup reply trace out ∧
      trace.length ≤ 90 ∧ Reloaded s out ∧
      EventImage out.mem (s.readReg64 (.gpr 21)) (received .macos req reply.reply) := by
  cases result : reply.reply with
  | oversized packet =>
    have valid := reply.accepted
    rw [result] at valid
    have h : Discv5.ShellSockaddr.SockaddrABI.macos = .windows := valid.1
    cases h
  | failed errno writes =>
    obtain ⟨front, first, second, tail, call, enter, target, args, initial, fetch, pointer,
      name, done, n, _, _, mem, _, _⟩ :=
      datagram_failure reply e.loans e.live e.pc e.slide e.fd e.size e.addressSize abi lookup result
    have restored := failure_reloaded e.live e.saved reply result base exports abi lookup mem
    refine ⟨_, _, ⟨_, _, _, call, enter, target, args, initial, .lookupError fetch pointer name done,
        rfl⟩, ?_, restored, ?_⟩
    · simp only [List.length_append, List.length_cons, List.length_nil]; omega
    · have code : errno.toBitVec.zeroExtend 64 = (UInt64.ofNat errno.toNat).toBitVec := by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_setWidth]
      rw [mem, code]
      exact idle_image _ _ _
  | transferred packet =>
    let v := datagramState s 8
    let r := completedReceive base exports process v abi reply
    obtain ⟨first, run, k, pc, live, sp, event, before, copy, args⟩ :=
      receive_setup e.loans e.live e.pc
    have grant : DeliveryLoans base v := by
      refine ⟨e.output.separate, ?_, e.output.room, e.output.apart, e.output.aligned⟩
      change (s.mem.write32 (s.sp + 192) 128).canWrite (s.readReg64 (.gpr 21)) eventCapacity = true
      unfold Memory.write32 Memory.canWrite
      rw [patch_allPerm, patch_allPerm, patch_allPerm, patch_allPerm]
      exact e.output.writable
    obtain ⟨stub, front, suffix, tail, t, call, enter, n, name, setup, steps, body, legal, bound,
        final, m, status, address, frame, len, dest, stack, _, returned, paddedSP, memory⟩ :=
      receive_transferred_exit abi packet result sender e.size rfl e.slide pc live before copy
        grant (endpoint packet result)
    have away : v.pc ≠ stop := by
      rw [show v.pc = _ from pc]; exact before.idle.outside ⟨188, by rw [Linked.length]; decide⟩
    obtain ⟨_, _, _, _, _, rpc, _, active, _, native⟩ :=
      receive_native_segment before.idle.image before.imports e.slide pc live away process abi reply
    have post := transferred_copyout reply packet result e.size before copy
    have mapped : Loaded Linked.words base r.mem := by rw [show r.mem = _ from native]; exact post.idle.image
    have entry := sender_entry (endpoint packet result) mapped active rpc
      (before.idle.outside LocalCall.endpoint.slot)
    obtain ⟨callPC,callMem,callLive,_⟩ := sender_call_state base r rpc
    obtain ⟨_,childPC,link,_⟩ := local_call .endpoint base stop (senderCallState base r) callPC
      (callLive.trans active) (callPC ▸ before.idle.outside LocalCall.endpoint.slot)
      (callMem ▸ mapped)
    have fit : (t.readReg64 (.gpr 22)).toNat ≤ packetCapacity := by
      rw [len, X86_64.NativeReceive.value, result, e.size]
      change min 1280 packet.bytes.length % 2^64 ≤ 1280
      have := Nat.min_le_left 1280 packet.bytes.length
      omega
    have restored := transferred_reloaded (r := r) e.saved reply packet result e.size rpc
      returned paddedSP (stack.trans sp) (dest.trans event) rfl native frame fit memory
    have data := transfer_data v process reply packet result e.size (s.readReg64 (.gpr 21))
      rfl rfl rfl e.data
    have kept := payload_after_endpoint (r := r) (t := t) rpc frame
      (bytes := packet.bytes.take req.capacity) (by rw [List.length_take, e.size]; exact Nat.min_le_left ..) data
    have dir : t.readReg64 (.gpr 21) = s.readReg64 (.gpr 21) := dest.trans event
    have written := sender_image (t := t) reply packet result e.size status
      (by rw [dir]; exact address) len (by rw [dir]; exact kept) memory
    rw [result, dir] at written
    refine ⟨_, _, ⟨_, _, _, run.append call, enter, name, ?_, ?_, .endpoint setup entry childPC link legal body final, rfl⟩,
      ?_, restored, written⟩
    · rw [args, e.fd, e.size]; rfl
    · rw [e.addressSize]; exact read_errno_write s.mem (s.sp + 192) 128
    · simp only [List.length_append, List.length_singleton, steps, k, n]; omega

end Discv5.ShellReceive.MacOS.ARM64
