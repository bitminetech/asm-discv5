import Proofs.ARM64.NativeEqual

namespace Discv5.ARM64.SHA256
open Arm64 Crypto.ARM64.Imported

abbrev Word := BitVec 64

def modelAuthority (mem : Memory) : Crypto.Baseline.Authority where
  readable p := mem.canRead p 1 = true
  writable p := mem.canWrite p 1 = true
  executable p := mem.canExec p 1 = true

theorem caller_from_view (base : Word) (s : State) (message : Crypto.Reference.ByteList)
    (extent : Nat) (entry : PermissionViewInputs base s message extent (modelAuthority s.mem))
    (loaded : (program base).CodeLoaded s.mem) :
    CallerEntry base s message extent where
  layout := entry.layout
  size64 := entry.size64
  accessible := entry.accessible
  headerFits := entry.headerFits
  length := entry.length
  messageAligned := entry.messageAligned
  digestAligned := entry.digestAligned
  stackAligned := entry.stackAligned
  stackAvailable := entry.stackAvailable
  inputValid := entry.inputValid
  outputValid := entry.outputValid
  stackValid := entry.stackValid
  imageValid := entry.imageValid
  outputInput := entry.outputInput
  outputStack := entry.outputStack
  outputImage := entry.outputImage
  stackInput := entry.stackInput
  stackImage := entry.stackImage
  inputRead := entry.inputAccessible
  stackRead := entry.stackRead
  stackWrite := entry.stackWrite
  outputWrite := entry.outputWrite
  sizeValue := entry.sizeValue
  offsetValue := entry.offsetValue
  countValue := entry.countValue
  bytes := entry.bytes
  pc := entry.pc
  running := entry.running
  loaded := loaded

def shaFuel (message : Crypto.Reference.ByteList) : Nat :=
  512 + 4000 * ((message.bytes.size + 8) / 64 + 1)

structure LinkedCall (base : Word) (s : State) (message : Crypto.Reference.ByteList)
    (extent : Nat) (fpcr : BitVec 32) (out : State) (observations : List InstructionObservation) : Prop where
  actualReturn : runToReturn (program base) (shaFuel message) s = some out
  actualSteps : Steps (program base) s out
  abi : ModeledCPUABI s out
  returnAddress : out.pc = s.readReg64 .x30
  status : out.readReg64 .x0 = 0#64
  running : out.status = .Running
  digest : memoryBytes32 out.mem (s.readReg64 .x1) = (Crypto.Reference.sha256 message).2.map UInt8.toBitVec
  frame : ∀ p, 416 ≤ (p - entryStack s).toNat → 32 ≤ (p - s.readReg64 .x1).toNat →
    out.mem.cells p = s.mem.cells p
  trace : runWordsObserved (wholeCallCode (BitVec.ofNat 64 message.bytes.size)) s = some (out, observations)
  auditedTrace : ∃ audited, SerialCallResult base s message extent (modelAuthority s.mem) fpcr audited observations

/-- Applies the named imported baseline and connects its observations to the
actual unchanged A64 execution on the caller's full memory. This preserves
unrelated logical permissions and proves access confinement of the actual run. -/
theorem sha_linked_call (base : Word) (s : State) (message : Crypto.Reference.ByteList)
    (extent : Nat) (fpcr : BitVec 32)
    (entry : PermissionViewInputs base s message extent (modelAuthority s.mem))
    (loaded : (program base).CodeLoaded s.mem) :
    ∃ out observations, LinkedCall base s message extent fpcr out observations := by
  have caller := caller_from_view base s message extent entry loaded
  obtain ⟨audited, observations, checked⟩ :=
    Crypto.ARM64.sha256.equal.referenceAndSafety.2 base s message extent (modelAuthority s.mem) fpcr entry
  obtain ⟨out, done, steps, stable, nonvolatile, sp, returnAddress, status, running, digest, frame, _, raw, rawTrace⟩ :=
    sha256_callable base s message extent caller
  have same : SamePublicCall s (logicalState base s message) :=
    ⟨rfl, rfl, rfl, rfl, (logicalMemory_read64 base s message _).symm⟩
  have observes := (sha256_observations_equal base s (logicalState base s message)
    message.bytes message.bytes (caller_entry_inputs base s message extent caller)
    (permission_view_inputs base s message extent (modelAuthority s.mem) entry)
    same rfl out audited raw observations rawTrace checked.safe.observed).1
  refine ⟨out, observations, done, steps, modeled_cpu_abi s out stable nonvolatile sp,
    returnAddress, status, running, digest, frame, ?_, ⟨audited, checked⟩⟩
  rw [← observes]
  exact rawTrace

end Discv5.ARM64.SHA256
