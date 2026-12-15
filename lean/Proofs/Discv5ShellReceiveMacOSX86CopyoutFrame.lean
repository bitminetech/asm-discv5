import Proofs.Discv5ShellReceiveMacOSX86ErrorExit
import Proofs.Discv5ShellReceiveMacOSX86LocalCalls
import Models.Discv5ShellEndpointX86_64

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Bucket.X86_64 (spillAddress spillRegister continuation)
open Discv5.ShellReceive.X86_64.Linux (popInstruction popState)
open Discv5.Action.X86_64 (Access)

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

open Discv5.Bucket.X86_64 (read_word_unchanged writeN_outside)
open Discv5.ShellReceive.X86_64.Linux (writePartial)
open Discv5.ShellReceive.MacOS.Imports (intelImages)
open Discv5.ShellReceive (ReceiveRequest senderCapacity packetCapacity)

def ApartBytes (p a : Val) (n : Nat) := ∀ j < n, a ≠ p + BitVec.ofNat 64 j

theorem partial_outside {p a : Val} {n : Nat} (m : Mem) (bytes : List (Fin n × UInt8))
    (apart : ApartBytes p a n) : (writePartial m p bytes).read a = m.read a := by
  induction bytes generalizing m with
  | nil => rfl
  | cons b bs ih =>
    exact (ih _).trans (Mem.read_write_ne _ _ _ _ (apart b.1.val b.1.isLt))

structure BuffersApart (u : Cpu) (process : ProcessView) (a : Val) : Prop where
  payload : ApartBytes u.regs.rsi a packetCapacity
  sender : ApartBytes u.regs.r8 a senderCapacity
  length : ApartBytes u.regs.r9 a 4
  errno : ApartBytes process.errnoAddress a 4

structure ReceiveApart (u : Cpu) (process : ProcessView) (a : Val) : Prop
    extends BuffersApart u process a where
  link : WordApart (u.regs.rsp - 8) a

theorem native_failed_outside {req : ReceiveRequest} {u : Cpu} {process : ProcessView}
    {a : Val} (free : BuffersApart u process a)
    (reply : NativeReceive req) {errno writes} (failed : reply.reply = .failed errno writes) :
    (receiveReturn process u reply).memory.read a = u.mem.read a := by
  simp only [receiveReturn, failed, ordinaryReturn, Option.elim_some, setErrno, NativeReceive.memory]
  let payload := writePartial u.mem u.regs.rsi writes
  let sender := writePartial payload u.regs.r8 reply.senderBytes
  have saved : sender.read a = u.mem.read a :=
    (partial_outside payload reply.senderBytes free.sender).trans (partial_outside u.mem writes free.payload)
  cases reply.returnedLength with
  | none =>
    exact (writeN_outside sender _ _ (errno.toBitVec.zeroExtend 64) 4 free.errno).trans saved
  | some len =>
    let m := sender.writeSize .d u.regs.r9 (len.toBitVec.zeroExtend 64)
    exact (writeN_outside m _ _ (errno.toBitVec.zeroExtend 64) 4 free.errno).trans
      ((writeN_outside sender _ _ (len.toBitVec.zeroExtend 64) 4 free.length).trans saved)

def EndpointProtected (s : Cpu) (safe : Val → Prop) :=
  ∀ i < (Discv5.ShellEndpoint.X86_64.image .macos).length,
    safe (LocalCall.target s.rip .endpoint + BitVec.ofNat 64 i)

def EndpointImage (s : Cpu) (m : Mem) :=
  Discv5.ShellEndpoint.X86_64.ImageLoaded .macos (LocalCall.target s.rip .endpoint) m

theorem EndpointImage.preserved {s : Cpu} {m n : Mem} (h : EndpointImage s m)
    (frame : EndpointProtected s (fun a => n.read a = m.read a)) : EndpointImage s n := by
  apply Eq.trans _ h
  unfold Discv5.ShellEndpoint.X86_64.memoryImage
  apply List.map_congr_left
  intro i hi
  exact congrArg UInt8.ofBitVec (frame i (List.mem_range.mp hi))

structure Stable (s : Cpu) (exports : String → Val) (m : Mem) : Prop where
  image : loaded m s.rip linkedBody
  saved : SavedFrame s m
  imports : ResolvedImports s.rip exports m
  endpoint : EndpointImage s m

structure Excludes (s : Cpu) (safe : Val → Prop) : Prop where
  text : ∀ i < linkedBody.length, safe (s.rip + BitVec.ofNat 64 i)
  registers : ∀ k ≤ 6, ∀ i < 8, safe (spillAddress s k + BitVec.ofNat 64 i)
  stub : ∀ i ∈ intelImages, ∀ n < i.trampolineCode.length,
    safe (rebaseAddress s.rip i.trampoline + BitVec.ofNat 64 n)
  slot : ∀ i ∈ intelImages, ∀ n < 8,
    safe (rebaseAddress s.rip i.pointerSlot + BitVec.ofNat 64 n)

  endpoint : EndpointProtected s safe

theorem Stable.preserved {s : Cpu} {exports : String → Val} {m m' : Mem} {safe : Val → Prop}
    (h : Stable s exports m) (grant : Excludes s safe)
    (frame : ∀ a, safe a → m'.read a = m.read a) : Stable s exports m' := by
  have words (k : Nat) (fit : k ≤ 6) :
      m'.readSize .q (spillAddress s k) = m.readSize .q (spillAddress s k) :=
    read_word_unchanged _ fun j hj => frame _ (grant.registers k fit j hj)
  have link := words 0 (by decide)
  rw [show spillAddress s 0 = s.regs.rsp by simp [spillAddress]] at link
  exact ⟨fun i hi => (frame _ (grant.text i hi)).trans (h.image i hi),
    ⟨link.trans h.saved.link, fun k hk => (words _ hk).trans (h.saved.regs k hk)⟩,
    imports_preserved h.imports (fun i hi n hn => frame _ (grant.stub i hi n hn))
      (fun i hi n hn => frame _ (grant.slot i hi n hn)),
    h.endpoint.preserved fun i hi => frame _ (grant.endpoint i hi)⟩

variable {s u : Cpu} {process : ProcessView} {exports : String → Val} {req : ReceiveRequest}

theorem receive_api_state
    (live : u.ms = none) (pc : u.rip = s.rip + 783)
    (target : canonical (rebaseAddress s.rip receiveImport.trampoline) = true) :
    let t := atReceive exports u
    t.mem = u.mem.writeSize .q (u.regs.rsp - 8) (importLink s.rip receiveImport) ∧
    t.regs.rsi = u.regs.rsi ∧ t.regs.r8 = u.regs.r8 ∧ t.regs.r9 = u.regs.r9 ∧
    t.regs.r12 = u.regs.r12 := by
  unfold atReceive beforeReceiveStub
  rw [import_execution s.rip receiveImport u live pc target]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem receive_failed_stable (entry : Stable s exports u.mem)
    (disjoint : Excludes s (ReceiveApart u process))
    (live : u.ms = none) (pc : u.rip = s.rip + 783)
    (target : canonical (rebaseAddress s.rip receiveImport.trampoline) = true)
    (reply : NativeReceive req) {errno writes} (failed : reply.reply = .failed errno writes) :
    Stable s exports (receiveReturn process (atReceive exports u) reply).memory := by
  obtain ⟨mem, rsi, r8, r9, _⟩ := receive_api_state (exports := exports) live pc target
  apply entry.preserved disjoint
  intro a free
  have grant : BuffersApart (atReceive exports u) process a :=
    ⟨by rw [rsi]; exact free.payload, by rw [r8]; exact free.sender,
      by rw [r9]; exact free.length, free.errno⟩
  rw [native_failed_outside grant reply failed, mem]
  exact free.link.read _ _

end Discv5.ShellReceive.MacOS.X86_64
