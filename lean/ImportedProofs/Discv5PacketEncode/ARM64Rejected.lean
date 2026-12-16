import ImportedProofs.Discv5PacketEncode.ARM64Checked

namespace Discv5.PacketEncode.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (write_bytes_preserves_read saved_length)
open Discv5.Bucket.ARM64 (pushed continuation slot stack)

set_option maxRecDepth 40000
set_option maxHeartbeats 7500000

variable {l : Layout} {i : Input} {s : State} {targets : Children} {calls : CallWords}

theorem rejected_run (valid : l.Valid i) (entry : SaveEntry targets calls s)
    (data : GuardInputs s i.flag.toBitVec l.recordCount
      (BitVec.ofNat 64 i.message.size) (BitVec.ofNat 64 l.packet.bytes))
    (read : ∀ k < 12, s.mem.canRead (slot (privateSP s) k) 8 = true)
    (failed : (l.statusChoice i).status ≠ 0#64) :
    let u := checkedState l s i
    let result := l.statusChoice i
    l.Correct i result ∧
    ∃ t, Path s.pc calls s (checkTrace targets l s i ++ finishTrace s u targets) t ∧
      t.pc = continuation s ∧ t.sp = s.sp ∧ t.status = .Running ∧
      (∀ a, ¬(stack s).Contains a → t.mem.cells a = s.mem.cells a) ∧
      t.readReg64 .x0 = result.status ∧
      (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 30 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)) ∧
      t.readReg64 (.gpr 18) = u.readReg64 (.gpr 18) ∧
      Discv5.NodeFind.ARM64.keptMachine t = Discv5.NodeFind.ARM64.keptMachine u := by
  unfold checkedState initialArgs
  have h := entry_contract valid entry data
  dsimp only [checkedState,initialArgs] at h
  obtain ⟨path,next,verdict,correct⟩ := h
  refine ⟨correct,?_⟩
  have readable : ∀ k < 12, (spilled s).canRead (slot (privateSP s) k) 8 = true :=
    fun k hk => write_bytes_preserves_read _ _ _ _ _ (read k hk)
  have exit : Cursor s.pc calls 148 (checkedState l s i) ∧
      (checkedState l s i).readReg64 .x0 = (l.statusChoice i).status := by
    unfold checkedState initialArgs
    cases h : l.statusChoice i <;> rw [h] at failed next verdict
    · exact ⟨next,verdict⟩
    · exact ⟨next,verdict⟩
    · exact False.elim (failed rfl)
  unfold checkedState initialArgs at exit
  obtain ⟨t,run,pc,ptr,live,mem,status,kept⟩ :=
    preflight_return entry i.flag.toBitVec l.recordCount (BitVec.ofNat 64 i.message.size)
      (BitVec.ofNat 64 l.packet.bytes) (l.statusChoice i).status readable (saved_image entry)
      exit.1 exit.2
  refine ⟨t,path.append run,pc,ptr,live,?_,status,kept⟩
  intro a outside
  rw [mem,spilled,privateSP]
  exact stack_prefix_outside entry (by rw [saved_length]; decide) outside

end Discv5.PacketEncode.ARM64
