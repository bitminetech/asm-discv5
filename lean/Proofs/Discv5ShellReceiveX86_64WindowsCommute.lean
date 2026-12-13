import Proofs.Discv5ShellReceiveX86_64WindowsInstructionPeer
import Proofs.Discv5ShellReceiveX86_64WindowsEndpointPeer

namespace Discv5.ShellReceive.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.ShellSend.X86_64.Linux (patch_readN)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private theorem owner_return_peer {g api table socket deadline owner a}
    (entry : Entry g api table socket deadline owner) (peer : Peer api owner a)
    (byte : BitVec 8) : resume (patch owner a byte) = resume owner :=
  patch_readN _ _ _ _ 8
    (peer_region peer (r := returnWord owner) (by simp [stableData])
      (entry.regionsValid _ (by simp [stableData])))

theorem Replay.commute {g api table socket deadline owner s t old final trace effects a}
    (entry : Entry g api table socket deadline owner) (peer : Peer api owner a)
    (byte : BitVec 8) (run : Replay g api owner socket s old trace effects t final) :
    Replay g api (patch owner a byte) socket (patch s a byte) old trace effects (patch t a byte) final := by
  induction run with
  | done => exact .done _ _
  | @instruction s t old final trace effects site instr live inside pc bytes decoded loan _ ih =>
    obtain ⟨newLoan, obs, exec⟩ := instruction_loan_peer peer site decoded live loan byte
    have fetch := (fetch_peer peer entry pc byte).trans bytes
    have insidePatched : (patch s a byte).rip ≠ resume (patch owner a byte) := by
      rw [owner_return_peer entry peer byte]
      exact inside
    have replay := Replay.instruction (owner := patch owner a byte) (s := patch s a byte)
      site instr live insidePatched pc fetch decoded newLoan (exec.symm ▸ ih)
    rwa [obs] at replay
  | @clock s next t old final trace childTrace effects c pc link frame childEntry child _ ih =>
    obtain ⟨checked, checkedRun⟩ := clock_child_peer entry peer pc frame childEntry c byte child
    have ret := child_return_peer entry peer frame byte
    exact .clock c pc (ret.symm ▸ link) frame checked checkedRun ih
  | @endpoint s next t old final trace childTrace effects pc link frame childEntry source target child _ ih =>
    obtain ⟨checked, checkedRun⟩ := endpoint_child_peer entry peer pc frame childEntry source target child byte
    have ret := child_return_peer entry peer frame byte
    exact .endpoint pc (ret.symm ▸ link) frame checked source target checkedRun ih
  | @poll s t trace effects final ms c result running pc link frame args loan _ ih =>
    have ret := child_return_peer entry peer frame byte
    have same := pollCall_peer peer loan byte
    have exec := (congrArg (fun m => nativeReturn c result.status m (patch s a byte))
      (pollMemory_peer peer loan result byte)).trans
      (nativeReturn_peer peer loan.1 c result.status (pollMemory result s) byte)
    have newLoan : pollLoan g (patch owner a byte) (patch s a byte) := by
      change pollLoan g owner (patch s a byte)
      unfold pollLoan
      rw [same]
      exact loan
    have replay := Replay.poll (owner := patch owner a byte) (s := patch s a byte)
      c result running pc (ret.symm ▸ link) frame (same.symm ▸ args) newLoan (exec.symm ▸ ih)
    rwa [same] at replay
  | @receive s t trace effects final c result running pc link frame args loan sender _ ih =>
    have ret := child_return_peer entry peer frame byte
    have same := receiveCall_peer peer loan byte
    have exec := (congrArg (fun m => nativeReturn c result.status m (patch s a byte))
      (receiveMemory_peer peer loan result byte)).trans
      (nativeReturn_peer peer loan.1 c result.status (receiveMemory result s) byte)
    have newLoan : receiveLoan g (patch owner a byte) (patch s a byte) := by
      change receiveLoan g owner (patch s a byte)
      unfold receiveLoan
      rw [same]
      exact loan
    have replay := Replay.receive (owner := patch owner a byte) (s := patch s a byte)
      c result running pc (ret.symm ▸ link) frame (same.symm ▸ args) newLoan
      (receiveSender_peer peer loan result byte sender) (exec.symm ▸ ih)
    rwa [same] at replay
  | @lastError s t trace effects final c value valid running pc link frame loan _ ih =>
    have ret := child_return_peer entry peer frame byte
    have exec := nativeReturn_peer peer loan c value.toBitVec s.mem byte
    exact .lastError c value valid running pc (ret.symm ▸ link) frame loan (exec.symm ▸ ih)

end Discv5.ShellReceive.X86_64.Windows
