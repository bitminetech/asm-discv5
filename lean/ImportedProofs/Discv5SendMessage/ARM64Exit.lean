import ImportedProofs.Discv5SendMessage.ARM64Finish
import ImportedProofs.Discv5SendMessage.Vault
import Proofs.Discv5SendMessageARM64Status
import Proofs.Discv5SendMessageARM64Saved

namespace Discv5.SendMessage.ARM64
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

open Discv5.Bucket.ARM64 (stack slot offset_in read_from_byte_grants continuation)
open Discv5.NodeFind.ARM64 (keptMachine)
variable {l : Layout} {i : Input} {initial s : State}

theorem restore_frame (entry : SaveEntry initial)
    (arch : l.isa = .arm64) (base : l.sp = initial.sp)
    (loaded : ImageLoaded initial.pc s.mem)
    (same : SameBytes (spilled initial) s.mem l.savedArea)
    (read : ∀ a, (stack initial).Contains a → s.mem.canRead a 1 = true) :
    SavedFrame initial s.mem := by
  have area : l.savedArea = ⟨(stack initial).base,96⟩ := by
    unfold Layout.savedArea Layout.saveDepth Layout.linkBytes
    rw [arch,base]
    rfl
  rw [area] at same
  refine ⟨loaded,fun k hk => same.word (8*k) (by change 8*k+8 ≤ 96; omega),?_⟩
  intro k hk
  apply read_from_byte_grants
  intro j hj
  apply read
  rw [slot,BitVec.add_assoc,← BitVec.ofNat_add]
  exact offset_in (stack_valid entry) (by change 8*k+j < 96; omega)

def returnTrace (initial : State) := [mark initial.pc 85] ++ finishTrace initial

theorem return_nonce (entry : SaveEntry initial)
    (arch : l.isa = .arm64) (base : l.sp = initial.sp)
    (cursor : Cursor initial 85 s) (sp : s.sp = privateSP initial)
    (head : s.readReg64 (.gpr 22) = l.header.base)
    (same : SameBytes (spilled initial) s.mem l.savedArea)
    (read : ∀ a, (stack initial).Contains a → s.mem.canRead a 1 = true)
    (result : Functional l i initial.mem s.mem) :
    ∃ t, Replay initial.pc (continuation initial) s (returnTrace initial) t ∧
      t.pc = continuation initial ∧ t.sp = initial.sp ∧ t.status = .Running ∧
      t.mem = s.mem ∧ t.readReg64 .x0 = l.nonce.base ∧
      (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 30 →
        t.readReg64 (.gpr r) = initial.readReg64 (.gpr r)) ∧
      t.readReg64 (.gpr 18) = s.readReg64 (.gpr 18) ∧
      keptMachine t = keptMachine s ∧ Functional l i initial.mem t.mem := by
  obtain ⟨step,next⟩ := nonce_pointer entry cursor
  have saved := restore_frame entry arch base cursor.image same read
  have post : AfterCursor initial 86 (returnPtr initial.pc s) :=
    ⟨next.pc,next.live,saved,sp⟩
  obtain ⟨t,tail,pc,top,live,mem,value,regs,r18,kept⟩ := finish entry post
  change t.mem = s.mem at mem
  change t.readReg64 .x0 = s.readReg64 (.gpr 22) + 16#64 at value
  rw [head,nonce_address] at value
  exact ⟨t,step.append tail,pc,top,live,mem,value,regs,r18,kept,mem.symm ▸ result⟩

end Discv5.SendMessage.ARM64
