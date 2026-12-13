import Proofs.Discv5ShellReceiveARM64WindowsSafety
import Proofs.Discv5ShellReceiveARM64LinuxTrapPeer

namespace Discv5.ShellReceive.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellReceive.WindowsBoundary
open Discv5.ShellSockaddr.ARM64 (observe)
open Discv5.ShellReceive.ARM64.Linux
  (Apart patch patch_readReg64 patch_allPerm patch_readable patch_read8 patch_read16 patch_read32 patch_read64
    patch_write16 patch_write32 patch_observe patch_fetch supported_patch supportedKind
    apart_prefix apart_suffix patch_setMem)
open Discv5.Bucket.ARM64 (offset_in)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

/-- A separately owned byte belongs to no executable, immutable or mutable
loan of this call. The named platform entry points and return remain immutable
for the duration even though they are outside the library segments. -/
def Peer (api : APIs) (owner : State) (address : Address) : Prop :=
  (∀ region ∈ linkedCode owner ++ stableData owner ++ ownerWrites owner, ¬region.Contains address) ∧
  ∀ pc ∈ [api.clock, api.poll, api.receive, api.error, resume owner],
    Apart address pc 4

private theorem InLoan.apart {regions : List Region} {peer address size}
    (loan : InLoan regions address size) (away : ∀ region ∈ regions, ¬region.Contains peer) :
    Apart peer address size := by
  intro i fit equal
  obtain ⟨r, member, inside⟩ := loan i fit
  exact away r member (equal ▸ inside)

private theorem Peer.read {api owner s a p n} (away : Peer api owner a)
    (loan : Reads owner s p n) : Apart a p n := by
  apply loan.1.apart
  intro r member
  apply away.1
  simp only [ownerReads, List.cons_append, List.mem_cons] at member
  rcases member with rfl | rfl | rfl | iat
  · simp [ownerWrites]
  · simp [stableData]
  · simp [stableData]
  · simp only [List.nil_append] at iat
    simp [stableData, iat]

private theorem Peer.write {api owner s a p n} (away : Peer api owner a)
    (loan : Writes owner s p n) : Apart a p n :=
  loan.1.apart (fun r member => away.1 r (by simp [member]))

private theorem reads_patch {api owner s a p n} (away : Peer api owner a)
    (loan : Reads owner s p n) (byte : BitVec 8) : Reads (patch owner a byte) (patch s a byte) p n :=
  ⟨loan.1, (patch_readable _ _ _ _ _ (away.read loan)).trans loan.2⟩

private theorem writes_patch {owner s p n} (loan : Writes owner s p n) (a : Address)
    (byte : BitVec 8) : Writes (patch owner a byte) (patch s a byte) p n :=
  ⟨loan.1, (patch_allPerm _ _ _ _ _ _).trans loan.2⟩

theorem instruction_patch {api owner s a instr} (away : Peer api owner a)
    (encoded : ImageInstruction owner.pc s.pc instr) (loan : AccessLoan owner s instr)
    (byte : BitVec 8) :
    (program owner.pc).evalInst instr (patch s a byte) =
      patch ((program owner.pc).evalInst instr s) a byte := by
  have check := encoded.classified
  simp only [classified, Bool.and_eq_true, Bool.or_eq_true] at check
  rcases check.1.1.1.1.1 with supported | branch
  · exact supported_patch _ s a byte instr supported
      (fun p n seen => away.read (loan.1 p n seen)) (fun p n seen => away.write (loan.2 p n seen))
  · cases instr <;> try cases branch
    rfl

theorem instruction_loan_patch {api owner s a instr} (away : Peer api owner a)
    (loan : AccessLoan owner s instr) (byte : BitVec 8) :
    AccessLoan (patch owner a byte) (patch s a byte) instr := by
  constructor <;> intro p n seen
  · rw [patch_observe] at seen
    exact reads_patch away (loan.1 p n seen) byte
  · rw [patch_observe] at seen
    exact writes_patch (loan.2 p n seen) a byte

private theorem poll_call_patch {api owner s a} (away : Peer api owner a)
    (loan : pollLoan owner s) (byte : BitVec 8) :
    pollCall (patch s a byte) = pollCall s := by
  have allowed := away.read loan.1
  have descriptor := patch_read64 s.mem a (pollCall s).record byte (apart_prefix allowed (by decide))
  have flags := patch_read16 s.mem a ((pollCall s).record + 8) byte
    (apart_suffix (off := 8) allowed (by decide))
  change (s.mem.write8 a byte).read64 (s.readReg64 .x0) = _ at descriptor
  change (s.mem.write8 a byte).read16 (s.readReg64 .x0 + 8) = _ at flags
  simp only [pollCall, patch_readReg64]
  change PollCall.mk _ _ _ ((s.mem.write8 a byte).read64 _) ((s.mem.write8 a byte).read16 _) = _
  rw [descriptor, flags]
  rfl

private theorem receive_call_patch {api owner s a} (away : Peer api owner a)
    (loan : receiveLoan owner s) (byte : BitVec 8) :
    receiveCall (patch s a byte) = receiveCall s := by
  have length := patch_read32 s.mem a (receiveCall s).senderLength byte (away.read loan.2.2.1)
  change (s.mem.write8 a byte).read32 (s.readReg64 (.gpr 5)) = _ at length
  simp only [receiveCall, patch_readReg64]
  change ReceiveCall.mk _ _ _ _ _ _ ((s.mem.write8 a byte).read32 _) = _
  rw [length]
  rfl

private theorem writeBytes_patch (m : Memory) (p a : Address) (byte : BitVec 8)
    (patches : List (Nat × UInt8)) (away : ∀ q ∈ patches, p + BitVec.ofNat 64 q.1 ≠ a) :
    writeBytes (m.write8 a byte) p patches = (writeBytes m p patches).write8 a byte := by
  unfold writeBytes
  induction patches generalizing m with
  | nil => rfl
  | cons pair rest ih =>
      simp only [List.foldl_cons]
      rw [Discv5.StoreBE.ARM64.write8_commute _ _ _ _ _ (Ne.symm (away pair (by simp)))]
      exact ih _ (fun q h => away q (by simp [h]))

private theorem poll_mem_patch {api owner s a} (away : Peer api owner a)
    (loan : pollLoan owner s) (byte : BitVec 8) (result : PollCompletion) :
    pollMemory result (patch s a byte) = (pollMemory result s).write8 a byte := by
  unfold pollMemory
  rw [poll_call_patch away loan byte]
  cases flags : result.revents with
  | none => rfl
  | some bits =>
      exact patch_write16 _ a _ byte bits (away.write loan.2)

private theorem receive_mem_patch {api owner s a socket} (away : Peer api owner a)
    (loan : receiveLoan owner s) (byte : BitVec 8) (result : ReceiveCompletion socket) :
    receiveMemory result (patch s a byte) = (receiveMemory result s).write8 a byte := by
  unfold receiveMemory
  rw [receive_call_patch away loan byte]
  dsimp only [patch, State.setMem]
  rw [writeBytes_patch _ _ _ _ _ (fun q listed => away.write loan.1 q.1 (result.payload_offsets q listed))]
  rw [writeBytes_patch _ _ _ _ _ (fun q listed => by
    obtain ⟨entry, _, rfl⟩ := List.mem_map.mp listed
    exact away.write loan.2.1 entry.1.val entry.1.isLt)]
  cases result.senderLength with
  | none => rfl
  | some len =>
      exact patch_write32 _ a _ byte len (away.write loan.2.2.2)

theorem native_poll_patch {api owner s a} (away : Peer api owner a)
    (loan : pollLoan owner s) (byte : BitVec 8) (c : Discv5.ShellNow.ARM64.System.Completion)
    (result : PollCompletion) :
    pollCall (patch s a byte) = pollCall s ∧
    pollLoan (patch owner a byte) (patch s a byte) ∧
    nativeReturn c result.status (pollMemory result (patch s a byte)) (patch s a byte) =
      patch (nativeReturn c result.status (pollMemory result s) s) a byte := by
  have same := poll_call_patch away loan byte
  refine ⟨same, ?_, ?_⟩
  · unfold pollLoan
    rw [same]
    exact ⟨reads_patch away loan.1 byte, writes_patch loan.2 a byte⟩
  · rw [poll_mem_patch away loan byte]
    rfl

theorem native_receive_patch {api owner s a socket} (away : Peer api owner a)
    (loan : receiveLoan owner s) (byte : BitVec 8) (c : Discv5.ShellNow.ARM64.System.Completion)
    (result : ReceiveCompletion socket) :
    receiveCall (patch s a byte) = receiveCall s ∧
    receiveLoan (patch owner a byte) (patch s a byte) ∧
    nativeReturn c result.status (receiveMemory result (patch s a byte)) (patch s a byte) =
      patch (nativeReturn c result.status (receiveMemory result s) s) a byte := by
  have same := receive_call_patch away loan byte
  refine ⟨same, ?_, ?_⟩
  · unfold receiveLoan
    dsimp only
    rw [same]
    exact ⟨writes_patch loan.1 a byte, writes_patch loan.2.1 a byte,
      reads_patch away loan.2.2.1 byte, writes_patch loan.2.2.2 a byte⟩
  · rw [receive_mem_patch away loan byte]
    rfl

theorem peer_region {api owner a} (away : Peer api owner a) {region : Region}
    (member : region ∈ linkedCode owner ++ stableData owner ++ ownerWrites owner)
    (valid : region.Valid) : Apart a region.base region.size :=
  fun j fit same => away.1 region member (same ▸ offset_in valid (i := j) fit)

private theorem patched_fields {s : State} {peer : Address} (byte : BitVec 8)
    (away : Apart peer (s.readReg64 .x0) 24) :
    Discv5.ShellEndpoint.ARM64.fields .windows (patch s peer byte) =
      Discv5.ShellEndpoint.ARM64.fields .windows s := by
  let p := s.readReg64 .x0
  have h0 := patch_read16 s.mem peer p byte (apart_prefix away (by decide))
  have h2 := patch_read8 s.mem peer (p + 2) byte (away 2 (by decide))
  have h3 := patch_read8 s.mem peer (p + 3) byte (away 3 (by decide))
  have h4 := patch_read32 s.mem peer (p + 4) byte (apart_suffix (off := 4) away (by decide))
  have h8 := patch_read64 s.mem peer (p + 8) byte (apart_suffix (off := 8) away (by decide))
  have h16 := patch_read64 s.mem peer (p + 16) byte (apart_suffix (off := 16) away (by decide))
  simp only [Discv5.ShellEndpoint.ARM64.fields, Discv5.ShellEndpoint.ARM64.familyTag,
    Discv5.ShellEndpoint.ARM64.family, Discv5.ShellEndpoint.ARM64.input, patch_readReg64,
    patch, State.setMem]
  change Discv5.ShellEndpoint.Sockaddr.mk
    (if (s.mem.write8 peer byte).read16 p = 2 then 2 else
      if (s.mem.write8 peer byte).read16 p = _ then 10 else 0)
      (UInt8.ofBitVec ((s.mem.write8 peer byte).read8 (p + 2)))
      (UInt8.ofBitVec ((s.mem.write8 peer byte).read8 (p + 3)))
      ((s.mem.write8 peer byte).read32 (p + 4))
      ((s.mem.write8 peer byte).read64 (p + 8))
      ((s.mem.write8 peer byte).read64 (p + 16)) = _
  rw [h0, h2, h3, h4, h8, h16]
  rfl

theorem receive_sender_patch {api owner s a socket} (away : Peer api owner a)
    (loan : receiveLoan owner s) (byte : BitVec 8) (result : ReceiveCompletion socket)
    (valid : receiveSenderValid s result) : receiveSenderValid (patch s a byte) result := by
  unfold receiveSenderValid at *
  cases reply : result.reply with
  | failed | oversized => trivial
  | transferred dg =>
      simp only [reply] at valid ⊢
      rw [receive_mem_patch away loan byte, receive_call_patch away loan byte]
      let written := (s.setMem (receiveMemory result s)).writeReg64 .x0 (receiveCall s).sender
      change Discv5.ShellEndpoint.reference
        (Discv5.ShellEndpoint.ARM64.fields .windows (patch written a byte)) = _
      rw [patched_fields byte]
      · exact valid
      · have source : written.readReg64 .x0 = (receiveCall s).sender := rfl
        rw [source]
        exact apart_prefix (away.write loan.2.1) (by decide)

end Discv5.ShellReceive.ARM64.Windows
