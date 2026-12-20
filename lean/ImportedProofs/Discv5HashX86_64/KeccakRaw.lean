import ImportedProofs.Discv5HashX86_64.ObservationCompatibility
import ImportedProofs.Discv5HashX86_64.Prepare
import Proofs.Keccak256.X86Equal

namespace Discv5.Hash.X86_64

open X86 Crypto.Baseline
open Crypto.Keccak256.X86_64
open Crypto.X86_64 (Event Environment ReportedAccess byteView savedReg platformState)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta memoryBytes32)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)

set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

theorem round_decoded : roundCode = some roundBody := by
  have decoded : roundCode.isSome = true := by decide +kernel
  cases known : roundCode with
  | none => simp [known] at decoded
  | some code => simp only [roundBody, known, Option.getD_some]

def KeccakProofAuthority (base : Val) (cpu : Cpu) (extent : Nat) : Authority where
  readable := (callMemory base cpu extent).scope.protected
  writable := (callMemory base cpu extent).scope.exclusive
  executable := (codeRegion base).Contains

def NamedKeccakCaller (base : Val) (cpu : Cpu) (message : Crypto.Reference.ByteList)
    (extent : Nat) (entry : MemoryEntry base cpu message extent (KeccakProofAuthority base cpu extent)) :
    Invocation base :=
  ⟨cpu, message, extent, KeccakProofAuthority base cpu extent, entry⟩

structure RawKeccakEntry (base : Val) (s : Cpu) (message : Crypto.Reference.ByteList)
    (extent : Nat) : Prop where
  call : CallEntry base s message
  code : loaded base s
  link : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  apart : ∀ i < 496, 32 ≤ (frameBase s + BitVec.ofNat 64 i - s.regs.get .rsi).toNat
  imageGrants : ImageGrants (logicalAuthority base (callMemory base s extent) message) base
  dataGrants : DataGranted (logicalAuthority base (callMemory base s extent) message)
    (callCode roundBody message.bytes) s
  scopeGrants : ScopedAuthority (callMemory base s extent).scope (logicalAuthority base (callMemory base s extent) message)
  digestValid : (callMemory base s extent).digest.Valid
  frameValid : (callMemory base s extent).frame.Valid
  alignedBridge : (s.regs.get .rsi).toNat % 8 = 0 →
    ∃ entry : MemoryEntry base s message extent (KeccakProofAuthority base s extent),
      ∀ env : Environment (callMemory base s extent).scope,
        ∃ out events, ScheduledExecution base (NamedKeccakCaller base s message extent entry).authority env
          0 s events out ∧ Result (NamedKeccakCaller base s message extent entry) out

structure RawKeccakResult (base : Val) (s out : Cpu) (message : Crypto.Reference.ByteList)
    (extent : Nat) (scope : BorrowScope) : Prop where
  status : out.regs.get .rax = BitVec.ofNat 64 (Crypto.Reference.keccak256 message).1
  returns : out.rip = s.mem.readSize .q (s.regs.get .rsp)
  running : out.ms = none
  stack : out.regs.get .rsp = s.regs.get .rsp + 8#64
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)
  platform : platformState out = platformState s
  digest : memoryBytes32 (byteView out.mem) (s.regs.get .rsi) =
    (Crypto.Reference.keccak256 message).2.map UInt8.toBitVec
  preservesBorrowed : ∀ p, scope.protected p →
    ¬(callMemory base s extent).frame.Contains p → ¬(callMemory base s extent).digest.Contains p →
      out.mem.read p = s.mem.read p

attribute [local irreducible] runRoundCode DataGranted roundBody

theorem raw_keccak_call_in_scope {base : Val} {s : Cpu} {message : Crypto.Reference.ByteList} {extent : Nat}
    (entry : RawKeccakEntry base s message extent) {scope : BorrowScope}
    (reads : ∀ p, (callMemory base s extent).scope.protected p → scope.protected p)
    (writes : ∀ p, (callMemory base s extent).scope.exclusive p → scope.exclusive p)
    (env : Environment scope) (tick : Nat) (startMemory : Mem)
    (same : KeepsBorrowed scope s.mem.read startMemory.read) :
    let code := callCode roundBody message.bytes
    let rights := logicalAuthority base (callMemory base s extent) message
    ∃ (out : Cpu) (events : List Event), ScheduledExecution base rights env tick {s with mem := startMemory} events out ∧
      RawKeccakResult base s out message extent scope ∧
      (∀ e ∈ events, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2)) ∧
      events = observations code s := by
  let code := callCode roundBody message.bytes
  let rights := logicalAuthority base (callMemory base s extent) message
  let serial := runRoundCode code s
  obtain ⟨events, native, _, status, stack, link, live, _, saved, digest, exterior⟩ :=
    native_call_from_grants (base := base) (code := roundBody) round_decoded s message entry.call
      entry.apart entry.link entry.code (authority := rights) entry.imageGrants entry.dataGrants
  obtain ⟨_, _, _, _, _, _, _, _, decodedPath⟩ :=
    decoded_call_matches (base := base) (code := roundBody) round_decoded s message entry.call entry.apart entry.link
  have run : Execution base rights s code events serial := native
  have path : AddressPath base s code := decodedPath
  have borrowed : ∀ e ∈ events, CallAccess (callMemory base s extent).scope (ReportedAccess e.1 e.2.1 e.2.2) :=
    run.borrowed_accesses entry.scopeGrants
  have access : ∀ e ∈ events, CallAccess scope (ReportedAccess e.1 e.2.1 e.2.2) := by
    intro e member
    have granted := borrowed e member
    exact ⟨fun p seen => reads p (granted.1 p seen), fun p seen => writes p (granted.2.1 p seen),
      granted.2.2.1, granted.2.2.2⟩
  obtain ⟨mem, scheduled, kept⟩ := AddressPath.schedule (base := base) (authority := rights) (s := s)
    (code := code) (events := events) path run entry.call.direction env access tick startMemory same
  have running : ({s with mem := startMemory} : Cpu).flags.df = false := entry.call.direction
  have platform := scheduled.platform running
  have res : RawKeccakResult base s {serial with mem := mem} message extent scope := by
    refine ⟨status, link, live, stack, saved, platform, ?_, ?_⟩
    · have expectedDigest : memoryBytes32 (byteView serial.mem) (s.regs.get .rsi) =
          (Crypto.Reference.keccak256 message).2.map UInt8.toBitVec := digest
      rw [← expectedDigest]
      apply Vector.ext
      intro i within
      have point := caller_region_contains_offset _ entry.digestValid i within
      simp only [memoryBytes32, Vector.getElem_ofFn, Crypto.X86_64.byteView_read]
      exact kept _ (reads _ (.inr (.inl point)))
    · intro p keptPoint notFrame notOutput
      have offStack := caller_outside_delta _ entry.frameValid p notFrame
      have offDigest := caller_outside_delta _ entry.digestValid p notOutput
      exact (kept p keptPoint).trans (exterior p (Nat.le_trans (by decide : 488 ≤ 496) offStack) offDigest)
  exact ⟨{serial with mem := mem}, events, scheduled, res, access, run.observations_eq⟩

end Discv5.Hash.X86_64
