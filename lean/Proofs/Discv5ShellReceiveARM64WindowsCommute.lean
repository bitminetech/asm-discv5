import Proofs.Discv5ShellReceiveARM64WindowsEndpointPeer

namespace Discv5.ShellReceive.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellReceive.ARM64.Linux
  (Apart patch patch_allPerm patch_readable patch_read64 patch_fetch patch_observe apart_prefix apart_suffix)
open Discv5.ShellReceive.WindowsBoundary

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem region_apart {api table socket deadline owner peer}
    (entry : Entry api table socket deadline owner) (away : Peer api owner peer)
    (r : Region) (member : r ∈ linkedCode owner ++ stableData owner ++ ownerWrites owner) :
    Apart peer r.base r.size :=
  peer_region away member (entry.regionsValid _ member)

private theorem mapped_apart {api table socket deadline owner peer pc instr}
    (entry : Entry api table socket deadline owner) (away : Peer api owner peer)
    (mapped : ImageInstruction owner.pc pc instr) : Apart peer pc 4 := by
  obtain ⟨base, text, member, slot, pc, _⟩ := mapped
  have code : (⟨base, text.length * 4⟩ : Region) ∈ linkedCode owner := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
    rcases member with h | h | h | h <;> cases h <;> simp [linkedCode, codeRegions, body, words,
      pollThunk, receiveThunk, errorThunk, Discv5.Baseline.arm64Image]
  have apart := region_apart entry away ⟨base, text.length * 4⟩ (by simp [code])
  rw [pc]
  exact apart_suffix (off := 4 * slot.val) apart (by change 4 * slot.val + 4 ≤ text.length * 4; have := slot.isLt; omega)

theorem Entry.peer {api table socket deadline owner peer}
    (entry : Entry api table socket deadline owner) (away : Peer api owner peer) (byte : BitVec 8) :
    Entry api table socket deadline (patch owner peer byte) := by
  let clockRegion := Discv5.ShellNow.ARM64.System.mainRegion .windows (clockState owner)
  let clockThunk := Discv5.ShellNow.ARM64.System.importRegion .windows (clockState owner)
  let clockSlot := Discv5.ShellNow.ARM64.System.slotRegion .windows (clockState owner)
  have code (r : Region) (member : r ∈ linkedCode owner) := region_apart entry away r (by simp [member])
  have data (r : Region) (member : r ∈ stableData owner) := region_apart entry away r (by simp [member])
  have out (r : Region) (member : r ∈ ownerWrites owner) := region_apart entry away r (by simp [member])
  have size : (Discv5.ShellEndpoint.ARM64.image .windows).length = 136 := by decide +kernel
  refine { entry with
    wrapper := loaded_patch entry.wrapper (code ⟨owner.pc, body.length⟩ (by simp [linkedCode, codeRegions])) byte
    pollThunkLoaded := loaded_patch entry.pollThunkLoaded (code ⟨pollPC owner.pc, 12⟩ (by simp [linkedCode, codeRegions])) byte
    receiveThunkLoaded := loaded_patch entry.receiveThunkLoaded (code ⟨receivePC owner.pc, 12⟩ (by simp [linkedCode, codeRegions])) byte
    errorThunkLoaded := loaded_patch entry.errorThunkLoaded (code ⟨errorPC owner.pc, 12⟩ (by simp [linkedCode, codeRegions])) byte
    clockLoaded := loaded_patch entry.clockLoaded (code clockRegion (by simp [clockRegion, linkedCode])) byte
    clockThunkLoaded := loaded_patch entry.clockThunkLoaded (code clockThunk (by simp [clockThunk, linkedCode])) byte
    endpointLoaded := endpoint_loaded_patch entry.endpointLoaded (code ⟨endpointPC owner.pc, 136⟩ (by simp [linkedCode, size])) byte
    clockIAT := (patch_read64 _ _ _ _ (data clockSlot (by simp [clockSlot, stableData]))).trans entry.clockIAT
    pollIAT := (patch_read64 _ _ _ _ (data ⟨iatSlot (pollPC owner.pc) 0xb80, 8⟩
      (by simp [stableData, iatRegions]))).trans entry.pollIAT
    receiveIAT := (patch_read64 _ _ _ _ (data ⟨iatSlot (receivePC owner.pc) 0xbb0, 8⟩
      (by simp [stableData, iatRegions]))).trans entry.receiveIAT
    errorIAT := (patch_read64 _ _ _ _ (data ⟨iatSlot (errorPC owner.pc) 0xb78, 8⟩
      (by simp [stableData, iatRegions]))).trans entry.errorIAT
    apiCode := ?_
    reads := ?_
    writes := ?_
    descriptor := ?_
    deadline := ?_ }
  · intro a listed
    have old := entry.apiCode a listed
    exact ⟨old.1, (patch_allPerm _ _ _ _ _ _).trans old.2⟩
  · intro r member
    change r ∈ stack owner :: stableData owner at member
    apply Eq.trans (patch_readable _ _ _ _ _ ?_) (entry.reads r member)
    rcases List.mem_cons.mp member with rfl | rest
    · exact out _ (by simp [ownerWrites])
    · exact data _ rest
  · intro r member
    exact (patch_allPerm _ _ _ _ _ _).trans (entry.writes r member)
  · exact (patch_read64 _ _ _ _ (apart_prefix (data (context owner) (by simp [stableData])) (by change 8 ≤ 64; decide))).trans
      entry.descriptor
  · exact (patch_read64 _ _ _ _ (data (deadlineWord owner) (by simp [stableData]))).trans entry.deadline

theorem Replay.commute {api table socket deadline owner s t old final trace effects peer}
    (entry : Entry api table socket deadline owner) (away : Peer api owner peer) (byte : BitVec 8)
    (run : Replay api owner socket s old trace effects t final) :
    Replay api (patch owner peer byte) socket (patch s peer byte) old trace effects (patch t peer byte) final := by
  induction run with
  | done => exact .done _ _
  | instruction instr live inside site fetched encoded loan _ ih =>
      have exec := instruction_patch away encoded loan byte
      have fetch := (patch_fetch _ _ peer byte (mapped_apart entry away encoded)).trans fetched
      have clone := Replay.instruction (owner := patch owner peer byte) (s := patch _ peer byte) instr live inside site fetch encoded (instruction_loan_patch away loan byte)
        (exec.symm ▸ ih)
      rwa [patch_observe] at clone
  | clock c pc link frame childEntry child _ ih =>
      obtain ⟨checked, lifted⟩ := clock_child_patch entry away pc frame childEntry c byte child
      exact .clock c pc link frame checked lifted ih
  | endpoint pc link childEntry source target child _ ih =>
      obtain ⟨checked, lifted⟩ := endpoint_child_patch entry away pc childEntry source target byte child
      exact .endpoint pc link checked (reads_patch away source byte) (writes_patch target peer byte) lifted ih
  | poll c result live pc link stack args loan _ ih =>
      obtain ⟨same, grant, exec⟩ := native_poll_patch away loan byte c result
      have clone := Replay.poll (owner := patch owner peer byte) (s := patch _ peer byte) c result live pc link stack (same.symm ▸ args) grant (exec.symm ▸ ih)
      rwa [same] at clone
  | receive c result live pc link stack args loan sender _ ih =>
      obtain ⟨same, grant, exec⟩ := native_receive_patch away loan byte c result
      have clone := Replay.receive (owner := patch owner peer byte) (s := patch _ peer byte) c result live pc link stack (same.symm ▸ args) grant
        (receive_sender_patch away loan byte result sender) (exec.symm ▸ ih)
      rwa [same] at clone
  | lastError c error valid live pc link stack _ ih =>
      exact .lastError c error valid live pc link stack ih

end Discv5.ShellReceive.ARM64.Windows
